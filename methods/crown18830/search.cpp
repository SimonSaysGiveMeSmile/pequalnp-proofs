// Finite synthesis on one-hot pairs. The seed circuit is the published L_meta_18822.
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <random>
#include <stdexcept>
#include <vector>

using Word = std::uint64_t;
constexpr int Inputs = 16;
struct Gate { char op; int a, b; };
using Net = std::vector<Gate>;
std::array<Word, Inputs> primary{};
Word target = 0;
std::mt19937 rng(18830);
int best = 1000;

Word apply(char op, Word a, Word b) { return op == '|' ? a | b : a & b; }

void report(const Net& net) {
    if (int(net.size()) >= best) return;
    best = net.size();
    std::ofstream out("best.gates");
    for (const auto& g : net) out << g.op << " " << g.a << " " << g.b << "\n";
    std::cout << "best circuit: " << best << " gates\n" << std::flush;
}

Net compact(const Net& net, int out) {
    std::vector<char> used(Inputs + net.size());
    std::vector<int> newId(Inputs + net.size());
    for (int i = 0; i < Inputs; ++i) newId[i] = i;
    used.at(out) = 1;
    for (int i = int(net.size())-1; i >= 0; --i) {
        if (used[Inputs+i]) { used.at(net[i].a) = 1; used.at(net[i].b) = 1; }
    }
    Net keep;
    for (int i = 0; i < int(net.size()); ++i) {
        if (!used[Inputs+i]) continue;
        newId[Inputs+i] = Inputs + keep.size();
        const auto& g = net[i];
        keep.push_back({g.op, newId[g.a], newId[g.b]});
    }
    return keep;
}

std::vector<Word> values(const Net& net, int force=-1, Word fixed=0) {
    std::vector<Word> result(primary.begin(),primary.end());
    result.reserve(Inputs+net.size());
    for (int i=0; i<int(net.size()); ++i) {
        const auto& g=net[i];
        result.push_back(i==force ? fixed : apply(g.op,result[g.a],result[g.b]));
    }
    return result;
}

// The zero wire is only bookkeeping for deleted inputs. Hash-consing removes its
// uses because OR with zero is the other input and AND with zero is zero.
struct Intern {
    std::array<Word,256> key{};
    std::array<int,256> value{}, generation{};
    int epoch=0;
    int get(Word w,int next) {
        auto h=w ^ (w>>33); h*=0xff51afd7ed558ccdULL; h^=h>>33;
        int i=h&255;
        while (generation[i]==epoch && key[i]!=w) i=(i+1)&255;
        if (generation[i]!=epoch) {generation[i]=epoch;key[i]=w;value[i]=next;}
        return value[i];
    }
};

std::vector<Net> restrictSeeds(const Net& source) {
    Intern table;
    int considered=0, eligible=0;
    std::vector<Net> seeds;
    const unsigned limit=1u<<26;
    for (unsigned subset=(1u<<8)-1; subset<limit;) {
        ++table.epoch; ++considered;
        std::array<int,141> id{};
        std::array<Word,110> v{};
        std::array<Gate,110> definition{};
        int next=Inputs+1, pos=0;
        table.get(0,0);
        for (int i=0;i<Inputs;++i) {v[i+1]=primary[i];table.get(primary[i],i+1);}
        for (int i=0;i<26;++i) if ((subset>>i)&1u) {id[i]=1+pos;id[26+i]=9+pos;++pos;}
        for (int i=0;i<int(source.size());++i) {
            const auto& g=source[i];int a=id[g.a],b=id[g.b];Word w=apply(g.op,v[a],v[b]);
            int dest=table.get(w,next);
            if(dest==next){definition[next]={g.op,a,b};v[next++]=w;}
            id[52+i]=dest;
        }
        int output=id[52+source.size()-1];
        if (v[output]!=target) throw std::runtime_error("seed output differs on promise");
        std::array<bool,110> used{};
        used[output]=true;
        int count=0;
        for(int i=next-1;i>Inputs;--i) if(used[i]) {
            ++count;used[definition[i].a]=used[definition[i].b]=true;
        }
        if(count<=29 || count<best) {
            if(used[0]) throw std::runtime_error("active temporary zero");
            int pick=-1;
            if(count<=29) {++eligible;pick=eligible<=100 ? eligible-1 : int(rng()%eligible);}
            if(count<best || (pick>=0 && pick<100)) {
                Net net; std::array<int,110> remap{};
                for(int i=1;i<=Inputs;++i)remap[i]=i-1;
                for(int i=Inputs+1;i<next;++i) if(used[i]){
                    remap[i]=Inputs+net.size();auto g=definition[i];net.push_back({g.op,remap[g.a],remap[g.b]});
                }
                report(net);
                if(pick>=0 && pick<100) {if(pick==int(seeds.size())) seeds.push_back(net); else seeds.at(pick)=net;}
            }
        }
        if(best<=25)break;
        unsigned low=subset&-subset, carry=subset+low;
        subset=carry|(((carry^subset)>>2)/low);
    }
    std::cout<<"examined "<<considered<<" induced eight-index restrictions, "<<eligible<<" near seeds\n"<<std::flush;
    return seeds;
}

void randomOrder(Net& net) {
    // Swapping adjacent independent gates changes which replacements are available.
    for (int k=0;k<3*int(net.size());++k) {
        int i=rng()%(net.size()-1), w=Inputs+i;
        if(net[i+1].a==w || net[i+1].b==w)continue;
        std::swap(net[i],net[i+1]);
        for(int j=i+2;j<int(net.size());++j)for(int* p:{&net[j].a,&net[j].b}){
            if(*p==w)*p=w+1;else if(*p==w+1)*p=w;
        }
    }
}

Net mutate(Net net) {
    randomOrder(net);
    int i=rng()%net.size(), w=Inputs+i;
    auto v=values(net);
    Word care=values(net,i,0).back() ^ values(net,i,~Word(0)).back();
    Word wanted=v[w]&care;
    // A neutral two-gate decomposition lets the walk cross between circuit shapes.
    if (int(net.size()) < best+4 && rng()%14==0) {
        for (int trial=0; trial<400; ++trial) {
            int a=rng()%w,b=rng()%w,c=rng()%w;
            char op=(rng()&1) ? '|' : '&', combine=(rng()&1) ? '|' : '&';
            Word intermediate=apply(op,v[a],v[b]);
            if(a==b || intermediate==v[a] || intermediate==v[b])continue;
            if((apply(combine,intermediate,v[c])&care)!=wanted)continue;
            for (int j=i+1;j<int(net.size());++j) {
                if(net[j].a>=w)++net[j].a;
                if(net[j].b>=w)++net[j].b;
            }
            net[i]={combine,w,c};
            net.insert(net.begin()+i,{op,a,b});
            return compact(net,Inputs+net.size()-1);
        }
    }
    std::vector<Gate> replacements;
    for(int a=0;a<w;++a){
        if((v[a]&care)==wanted) {
            for(int j=i+1;j<int(net.size());++j){
                if(net[j].a==w)net[j].a=a;
                if(net[j].b==w)net[j].b=a;
            }
            return compact(net,i+1==int(net.size()) ? a : Inputs+net.size()-1);
        }
        for(int b=0;b<a;++b)for(char op:{'|','&'}) {
            if((apply(op,v[a],v[b])&care)==wanted)replacements.push_back({op,a,b});
        }
    }
    if(!replacements.empty())net[i]=replacements[rng()%replacements.size()];
    return compact(net,Inputs+net.size()-1);
}

int main(int argc,char** argv) {
    int seconds=argc>1 ? std::stoi(argv[1]) : 180;
    if(argc>2)rng.seed(std::stoul(argv[2]));
    for(int r=0;r<8;++r)for(int c=0;c<8;++c){
        Word bit=Word(1)<<(8*r+c);primary[r]|=bit;primary[8+c]|=bit;if(r!=c)target|=bit;
    }
    std::ifstream input("methods/crown18830/source.gates");Net source;Gate g{};
    while(input>>g.op>>g.a>>g.b)source.push_back(g);
    if(source.size()!=89)throw std::runtime_error("expected the published 89 gates");
    auto seeds=restrictSeeds(source);
    if(seeds.empty()||best<=25)return 0;
    { Net incumbent;std::ifstream file("best.gates");while(file>>g.op>>g.a>>g.b)incumbent.push_back(g);seeds.push_back(incumbent); }
    auto until=std::chrono::steady_clock::now()+std::chrono::seconds(seconds);
    unsigned long walks=0;
    while(std::chrono::steady_clock::now()<until && best>25) {
        ++walks;
        Net net=seeds[rng()%seeds.size()];
        for(int k=0;k<120 && best>25;++k){
            net=mutate(net);
            if(int(net.size())<=best){
                if(values(net).back()!=target)throw std::runtime_error("invalid replacement");
                if(int(net.size())<best) {report(net);seeds.push_back(net);}
                else if(rng()%100==0)seeds[rng()%seeds.size()]=net;
            }
        }
    }
    std::cout<<"walks: "<<walks<<"; best witness: "<<best<<"\n";
}
