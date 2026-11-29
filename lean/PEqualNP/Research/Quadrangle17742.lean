import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Research.Quadrangle17742

open PEqualNP.HeptadCover

abbrev Point := Fin 13
abbrev Site := Point × Point
private abbrev Row := Finset Point × ℕ

def admissible (q : Finset Point) (s : Site) : Prop :=
  s.1 ∈ singerLines3 s.2 ∧ s.1 ∉ q ∧ s.2 ∉ missLines singerLines3 q

instance (q : Finset Point) (s : Site) : Decidable (admissible q s) := by
  unfold admissible
  infer_instance

def common (q r : Finset Point) : Finset Site :=
  Finset.univ.filter fun s => admissible q s ∧ admissible r s

private def site (i : ℕ) : Site :=
  let l := i / 4
  let d := ([0, 1, 3, 9] : List ℕ).getD (i % 4) 0
  (⟨(l + d) % 13, Nat.mod_lt _ (by decide)⟩, ⟨l % 13, Nat.mod_lt _ (by decide)⟩)

private theorem distinctSites : ∀ i j : Fin 52, site i.val = site j.val → i = j := by
  decide +kernel

private def ones : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => n % 2 + ones k (n / 2)

private theorem ones_le (k n : ℕ) : ones k n ≤ n.bitIndices.length := by
  induction k generalizing n with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have h := ih (n / 2)
    have rem := Nat.mod_lt n (by decide : 0 < 2)
    have division := Nat.div_add_mod n 2
    by_cases h0 : n % 2 = 0
    · have e : 2 * (n / 2) = n := by omega
      have len : n.bitIndices.length = (n / 2).bitIndices.length := calc
        n.bitIndices.length = (2 * (n / 2)).bitIndices.length :=
          congrArg (fun t : ℕ => t.bitIndices.length) e.symm
        _ = _ := by simp
      simpa only [ones, h0, Nat.zero_add, len] using h
    · have h1 : n % 2 = 1 := by omega
      have e : 2 * (n / 2) + 1 = n := by omega
      have len : n.bitIndices.length = (n / 2).bitIndices.length + 1 := calc
        n.bitIndices.length = (2 * (n / 2) + 1).bitIndices.length :=
          congrArg (fun t : ℕ => t.bitIndices.length) e.symm
        _ = _ := by simp
      simp only [ones, h1, len]
      omega

private def rows0 : List Row := [
  ({0, 1, 2, 5}, 2739364625189580),
  ({0, 1, 2, 6}, 2730087478181580),
  ({0, 1, 2, 7}, 2598149825957580),
  ({0, 1, 2, 11}, 2719139625371340),
  ({0, 1, 4, 6}, 3856017583935660),
  ({0, 1, 4, 8}, 1613012821004460),
  ({0, 1, 4, 11}, 3845005055023020),
  ({0, 1, 4, 12}, 3548910009602220),
  ({0, 1, 5, 10}, 3864030416800620),
  ({0, 1, 5, 11}, 3845520449930220),
  ({0, 1, 5, 12}, 3548330187914220),
  ({0, 1, 6, 7}, 3715253755162860),
  ({0, 1, 6, 12}, 3540084084650220)]

private def rows1 : List Row := [
  ({0, 1, 7, 8}, 1472309641806060),
  ({0, 1, 7, 10}, 3723842634842220),
  ({0, 1, 8, 10}, 1612839948583020),
  ({0, 1, 8, 11}, 1593238791587820),
  ({0, 1, 10, 12}, 3547645947113580),
  ({0, 2, 3, 4}, 2545401480006810),
  ({0, 2, 3, 6}, 2536575319125210),
  ({0, 2, 3, 7}, 2668516415368410),
  ({0, 2, 3, 10}, 2545164183137370),
  ({0, 2, 4, 6}, 2536603504778910),
  ({0, 2, 4, 9}, 2546353016594070),
  ({0, 2, 4, 11}, 2789474002458270),
  ({0, 2, 5, 6}, 2537054475238110)]

private def rows2 : List Row := [
  ({0, 2, 5, 9}, 2545837635078870),
  ({0, 2, 5, 10}, 2544616589298270),
  ({0, 2, 7, 10}, 2668311330623070),
  ({0, 2, 7, 11}, 2648774598133470),
  ({0, 2, 9, 10}, 2545153378553430),
  ({0, 2, 9, 11}, 2790461777839830),
  ({0, 3, 4, 8}, 1419496635420090),
  ({0, 3, 4, 10}, 3671094037237050),
  ({0, 3, 4, 11}, 3915375670904250),
  ({0, 3, 5, 6}, 3662956395342090),
  ({0, 3, 5, 8}, 1420012030388490),
  ({0, 3, 5, 10}, 3670514231273850),
  ({0, 3, 5, 12}, 3618700819523850)]

private def rows3 : List Row := [
  ({0, 3, 6, 7}, 3785620360244490),
  ({0, 3, 6, 8}, 1410735134977290),
  ({0, 3, 7, 11}, 3774672491767050),
  ({0, 3, 7, 12}, 3478513021840650),
  ({0, 3, 8, 11}, 1663605396727050),
  ({0, 3, 10, 12}, 3618012536466810),
  ({0, 3, 11, 12}, 3599506596128010),
  ({0, 4, 6, 8}, 1410702922649790),
  ({0, 4, 6, 9}, 3663456961466550),
  ({0, 4, 8, 10}, 1419291550732350),
  ({0, 4, 9, 10}, 3671019059859510),
  ({0, 4, 9, 12}, 3619201621577910),
  ({0, 4, 10, 12}, 3618044748648510)]

private def rows4 : List Row := [
  ({0, 4, 11, 12}, 3599470357272510),
  ({0, 5, 6, 9}, 3662941564287750),
  ({0, 5, 6, 12}, 3609903080225550),
  ({0, 5, 8, 9}, 1419937052953350),
  ({0, 5, 8, 10}, 1418776153492350),
  ({0, 5, 8, 11}, 1664088579310350),
  ({0, 5, 9, 11}, 3915812077634310),
  ({0, 5, 11, 12}, 3598954975818510),
  ({0, 6, 7, 8}, 1533882282520590),
  ({0, 6, 7, 12}, 3469719073140750),
  ({0, 6, 8, 9}, 1411690698092550),
  ({0, 6, 9, 12}, 3610439885205510),
  ({0, 7, 8, 9}, 1543631810002950)]

private def rows5 : List Row := [
  ({0, 7, 8, 11}, 1522870005204750),
  ({0, 7, 9, 10}, 3794198419669110),
  ({0, 7, 9, 11}, 3775628054824710),
  ({0, 7, 9, 12}, 3478502217314310),
  ({0, 7, 10, 12}, 3477277145002110),
  ({0, 8, 9, 10}, 1419248785621110),
  ({0, 9, 11, 12}, 3599427592222470),
  ({1, 2, 3, 6}, 3297437356698825),
  ({1, 2, 3, 7}, 3149003004570825),
  ({1, 2, 3, 8}, 1038000568986825),
  ({1, 2, 3, 12}, 2973837359606985),
  ({1, 2, 5, 7}, 3149486187154125),
  ({1, 2, 5, 9}, 3290206999218885)]

private def rows6 : List Row := [
  ({1, 2, 5, 12}, 2973285724551885),
  ({1, 2, 6, 11}, 3277691512993485),
  ({1, 2, 6, 12}, 2981532043067085),
  ({1, 2, 7, 8}, 897264926789325),
  ({1, 2, 8, 9}, 1038956132044485),
  ({1, 2, 8, 11}, 1034687001659085),
  ({1, 2, 9, 11}, 3287441040475845),
  ({1, 2, 9, 12}, 2973822528552645),
  ({1, 3, 4, 5}, 194027033774505),
  ({1, 3, 4, 7}, 52808459668905),
  ({1, 3, 4, 8}, 2163865999560105),
  ({1, 3, 4, 11}, 190230283863465),
  ({1, 3, 5, 7}, 53259430128105)]

private def rows7 : List Row := [
  ({1, 3, 5, 10}, 209251619170665),
  ({1, 3, 5, 12}, 4099187392997865),
  ({1, 3, 6, 7}, 60474957475305),
  ({1, 3, 6, 10}, 201005514927465),
  ({1, 3, 6, 11}, 181468782437865),
  ({1, 3, 8, 11}, 2160584643634665),
  ({1, 3, 8, 12}, 1847996923801065),
  ({1, 3, 10, 11}, 190057410520425),
  ({1, 3, 10, 12}, 4114991799102825),
  ({1, 4, 5, 9}, 193948029868965),
  ({1, 4, 5, 11}, 190709439976365),
  ({1, 4, 5, 12}, 4099215578651565),
  ({1, 4, 6, 7}, 60507169657005)]

private def rows8 : List Row := [
  ({1, 4, 6, 9}, 202194349363365),
  ({1, 4, 6, 11}, 181432544565165),
  ({1, 4, 7, 8}, 2023130608095405),
  ({1, 4, 7, 9}, 53764022784165),
  ({1, 4, 8, 12}, 1847964712456365),
  ({1, 4, 9, 12}, 4099688210780325),
  ({1, 5, 7, 9}, 53248625544165),
  ({1, 5, 7, 10}, 68516227648365),
  ({1, 5, 9, 11}, 190666674865125),
  ({1, 5, 10, 11}, 189509801935725),
  ({1, 6, 7, 10}, 60269872787565),
  ({1, 6, 9, 10}, 200994710401125),
  ({1, 6, 9, 11}, 182420319025125)]

private def rows9 : List Row := [
  ({1, 6, 9, 12}, 4107419132113125),
  ({1, 6, 10, 12}, 4106198086332525),
  ({1, 7, 8, 9}, 2024118383476965),
  ({1, 7, 9, 10}, 69053032628325),
  ({1, 8, 9, 10}, 2180110823194725),
  ({1, 8, 9, 12}, 1847921946423525),
  ({1, 8, 10, 11}, 2160379558889325),
  ({1, 8, 10, 12}, 1863253721378925),
  ({1, 9, 10, 11}, 189982433085285),
  ({2, 3, 4, 7}, 3219401806105755),
  ({2, 3, 4, 8}, 844452172057755),
  ({2, 3, 4, 9}, 3097210221677715),
  ({2, 3, 6, 8}, 852183093390555)]

private def rows10 : List Row := [
  ({2, 3, 6, 10}, 3103716086426715),
  ({2, 3, 7, 12}, 2903468306820315),
  ({2, 3, 8, 9}, 845439946517715),
  ({2, 3, 9, 10}, 3112499230600275),
  ({2, 3, 9, 12}, 3044193144433875),
  ({2, 3, 10, 12}, 3059460746538075),
  ({2, 4, 5, 6}, 3104432540392080),
  ({2, 4, 5, 8}, 844935354702480),
  ({2, 4, 5, 9}, 3096658601368215),
  ({2, 4, 5, 12}, 3043684541815440),
  ({2, 4, 6, 8}, 852150882049680),
  ({2, 4, 6, 11}, 3348025906730640),
  ({2, 4, 7, 8}, 967599319604880)]

private def rows11 : List Row := [
  ({2, 4, 7, 11}, 3216088238839440),
  ({2, 4, 7, 12}, 2903500519005840),
  ({2, 4, 9, 12}, 3044156906561175),
  ({2, 4, 11, 12}, 3040918568326800),
  ({2, 5, 6, 10}, 3103168477903440),
  ({2, 5, 6, 12}, 3051351039621840),
  ({2, 5, 7, 8}, 968114714512080),
  ({2, 5, 7, 10}, 3235109589813840),
  ({2, 5, 7, 12}, 2902920713042640),
  ({2, 5, 8, 9}, 844892337933015),
  ({2, 5, 8, 10}, 860224364546640),
  ({2, 6, 8, 10}, 851978008706640),
  ({2, 6, 8, 11}, 1096259642373840)]

private def rows12 : List Row := [
  ({2, 6, 10, 12}, 3050666797842000),
  ({2, 6, 11, 12}, 3032156830971600),
  ({2, 7, 8, 11}, 964317964601040),
  ({2, 7, 10, 11}, 3215915366418000),
  ({2, 7, 10, 12}, 2918725104402000),
  ({2, 8, 9, 10}, 860696744037975),
  ({2, 8, 10, 11}, 1104848522053200),
  ({2, 9, 10, 11}, 3356575779522135),
  ({2, 9, 11, 12}, 3040875550635735),
  ({2, 10, 11, 12}, 3039718929364560),
  ({3, 4, 5, 8}, 1970832996616635),
  ({3, 4, 5, 9}, 435870812595),
  ({3, 4, 5, 10}, 15767645767995)]

private def rows13 : List Row := [
  ({3, 4, 7, 9}, 124130612137395),
  ({3, 4, 7, 11}, 119861481751995),
  ({3, 4, 9, 10}, 16240262171955),
  ({3, 4, 10, 11}, 260391788528955),
  ({3, 5, 6, 7}, 131324745197835),
  ({3, 5, 6, 9}, 8166793128195),
  ({3, 5, 6, 10}, 6941720815995),
  ({3, 5, 7, 9}, 123615230683395),
  ({3, 5, 7, 12}, 4028818606614795),
  ({3, 5, 8, 9}, 1970790231566595),
  ({3, 5, 8, 12}, 1917815920355595),
  ({3, 6, 7, 11}, 111099745379595),
  ({3, 6, 8, 9}, 1979036550081795)]

private def rows14 : List Row := [
  ({3, 6, 8, 11}, 2222157535945995),
  ({3, 6, 9, 10}, 7478524816755),
  ({3, 6, 9, 11}, 252790950634755),
  ({3, 7, 9, 11}, 120849257194755),
  ({3, 7, 9, 12}, 4029355395869955),
  ({3, 8, 9, 12}, 1918288551505155),
  ({3, 8, 11, 12}, 1915049961612555),
  ({3, 9, 10, 11}, 260349022496115),
  ({3, 9, 11, 12}, 4166777470739715),
  ({3, 10, 11, 12}, 4165616571278715),
  ({4, 5, 6, 9}, 8130554272695),
  ({4, 5, 6, 10}, 6973933001520),
  ({4, 5, 6, 11}, 252282332287920)]

private def rows15 : List Row := [
  ({4, 5, 8, 10}, 1986089794198320),
  ({4, 5, 8, 12}, 1917783708031920),
  ({4, 5, 10, 11}, 259844194751280),
  ({4, 5, 11, 12}, 4166268616463280),
  ({4, 6, 7, 8}, 2101195923165360),
  ({4, 6, 7, 10}, 130668690051120),
  ({4, 6, 7, 11}, 111067533055920),
  ({4, 6, 8, 10}, 1977843690934320),
  ({4, 6, 9, 10}, 7446313472055),
  ({4, 7, 8, 12}, 1777595926073520),
  ({4, 7, 9, 10}, 139387409715255),
  ({4, 7, 9, 12}, 4029323183542455),
  ({4, 7, 10, 11}, 119656397068080)]

private def rows16 : List Row := [
  ({4, 7, 10, 12}, 4044655210156080),
  ({4, 8, 10, 12}, 1933588115116080),
  ({4, 10, 11, 12}, 4165584359937840),
  ({5, 6, 7, 10}, 130088868363120),
  ({5, 6, 7, 11}, 111582928024320),
  ({5, 6, 7, 12}, 4036517316606720),
  ({5, 6, 9, 11}, 252239315579655),
  ({5, 6, 11, 12}, 4157507116020480),
  ({5, 7, 8, 9}, 2093937379052295),
  ({5, 7, 8, 11}, 2090699040817920),
  ({5, 7, 8, 12}, 1777080528894720),
  ({5, 7, 9, 11}, 120301663355655),
  ({5, 7, 10, 11}, 119141015552880)]

private def rows17 : List Row := [
  ({5, 8, 10, 11}, 2230198555444080),
  ({5, 8, 11, 12}, 1914502353089280),
  ({6, 7, 8, 11}, 2081421893809920),
  ({6, 7, 8, 12}, 1785326848389120),
  ({6, 7, 10, 12}, 4035829049274480),
  ({6, 8, 9, 10}, 1977800673243255),
  ({6, 8, 9, 12}, 1925987261493255),
  ({6, 8, 10, 12}, 1924826613690480),
  ({6, 8, 11, 12}, 1906256248846080),
  ({6, 9, 11, 12}, 4157979495511815),
  ({7, 8, 9, 12}, 1777552909365255),
  ({7, 9, 10, 11}, 119613380298615),
  ({8, 10, 11, 12}, 1913814084777840)]

private def rows : List Row := rows0 ++ rows1 ++ rows2 ++ rows3 ++ rows4 ++ rows5 ++ rows6 ++ rows7 ++ rows8 ++ rows9 ++ rows10 ++ rows11 ++ rows12 ++ rows13 ++ rows14 ++ rows15 ++ rows16 ++ rows17

set_option maxRecDepth 12000 in
private theorem prices0 : ∀ a ∈ rows0, ∀ b ∈ rows, 6 ≤ ones 52 (a.2 &&& b.2) := by
  decide +kernel

set_option maxRecDepth 12000 in
private theorem prices1 : ∀ a ∈ rows1, ∀ b ∈ rows, 6 ≤ ones 52 (a.2 &&& b.2) := by
  decide +kernel

set_option maxRecDepth 12000 in
private theorem prices2 : ∀ a ∈ rows2, ∀ b ∈ rows, 6 ≤ ones 52 (a.2 &&& b.2) := by
  decide +kernel

set_option maxRecDepth 12000 in
private theorem prices3 : ∀ a ∈ rows3, ∀ b ∈ rows, 6 ≤ ones 52 (a.2 &&& b.2) := by
  decide +kernel

set_option maxRecDepth 12000 in
private theorem prices4 : ∀ a ∈ rows4, ∀ b ∈ rows, 6 ≤ ones 52 (a.2 &&& b.2) := by
  decide +kernel

set_option maxRecDepth 12000 in
private theorem prices5 : ∀ a ∈ rows5, ∀ b ∈ rows, 6 ≤ ones 52 (a.2 &&& b.2) := by
  decide +kernel

set_option maxRecDepth 12000 in
private theorem prices6 : ∀ a ∈ rows6, ∀ b ∈ rows, 6 ≤ ones 52 (a.2 &&& b.2) := by
  decide +kernel

set_option maxRecDepth 12000 in
private theorem prices7 : ∀ a ∈ rows7, ∀ b ∈ rows, 6 ≤ ones 52 (a.2 &&& b.2) := by
  decide +kernel

set_option maxRecDepth 12000 in
private theorem prices8 : ∀ a ∈ rows8, ∀ b ∈ rows, 6 ≤ ones 52 (a.2 &&& b.2) := by
  decide +kernel

set_option maxRecDepth 12000 in
private theorem prices9 : ∀ a ∈ rows9, ∀ b ∈ rows, 6 ≤ ones 52 (a.2 &&& b.2) := by
  decide +kernel

set_option maxRecDepth 12000 in
private theorem prices10 : ∀ a ∈ rows10, ∀ b ∈ rows, 6 ≤ ones 52 (a.2 &&& b.2) := by
  decide +kernel

set_option maxRecDepth 12000 in
private theorem prices11 : ∀ a ∈ rows11, ∀ b ∈ rows, 6 ≤ ones 52 (a.2 &&& b.2) := by
  decide +kernel

set_option maxRecDepth 12000 in
private theorem prices12 : ∀ a ∈ rows12, ∀ b ∈ rows, 6 ≤ ones 52 (a.2 &&& b.2) := by
  decide +kernel

set_option maxRecDepth 12000 in
private theorem prices13 : ∀ a ∈ rows13, ∀ b ∈ rows, 6 ≤ ones 52 (a.2 &&& b.2) := by
  decide +kernel

set_option maxRecDepth 12000 in
private theorem prices14 : ∀ a ∈ rows14, ∀ b ∈ rows, 6 ≤ ones 52 (a.2 &&& b.2) := by
  decide +kernel

set_option maxRecDepth 12000 in
private theorem prices15 : ∀ a ∈ rows15, ∀ b ∈ rows, 6 ≤ ones 52 (a.2 &&& b.2) := by
  decide +kernel

set_option maxRecDepth 12000 in
private theorem prices16 : ∀ a ∈ rows16, ∀ b ∈ rows, 6 ≤ ones 52 (a.2 &&& b.2) := by
  decide +kernel

set_option maxRecDepth 12000 in
private theorem prices17 : ∀ a ∈ rows17, ∀ b ∈ rows, 6 ≤ ones 52 (a.2 &&& b.2) := by
  decide +kernel

private theorem allRows : ∀ a ∈ rows, ∀ b ∈ rows, 6 ≤ ones 52 (a.2 &&& b.2) := by
  intro a ha
  simp only [rows, List.mem_append] at ha
  rcases ha with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16 | h17
  · exact prices0 a h0
  · exact prices1 a h1
  · exact prices2 a h2
  · exact prices3 a h3
  · exact prices4 a h4
  · exact prices5 a h5
  · exact prices6 a h6
  · exact prices7 a h7
  · exact prices8 a h8
  · exact prices9 a h9
  · exact prices10 a h10
  · exact prices11 a h11
  · exact prices12 a h12
  · exact prices13 a h13
  · exact prices14 a h14
  · exact prices15 a h15
  · exact prices16 a h16
  · exact prices17 a h17

set_option maxRecDepth 12000 in
private theorem covers : quadrangles singerLines3 ⊆ (rows.map Prod.fst).toFinset := by
  decide +kernel

set_option maxRecDepth 12000 in
private theorem decode : ∀ a ∈ rows, ∀ i ∈ a.2.bitIndices,
    i < 52 ∧ admissible a.1 (site i) := by
  decide +kernel

theorem common_card (q r : Finset Point) (hq : q ∈ quadrangles singerLines3)
    (hr : r ∈ quadrangles singerLines3) : 6 ≤ (common q r).card := by
  have qa := covers hq
  have rb := covers hr
  simp only [List.mem_toFinset, List.mem_map] at qa rb
  obtain ⟨a, ha, eqa⟩ := qa
  obtain ⟨b, hb, erb⟩ := rb
  let ns := (a.2 &&& b.2).bitIndices.toFinset
  have info (i : ℕ) (hi : i ∈ ns) :
      i < 52 ∧ admissible q (site i) ∧ admissible r (site i) := by
    have mem : i ∈ (a.2 &&& b.2).bitIndices := List.mem_toFinset.mp hi
    have bits : a.2.testBit i = true ∧ b.2.testBit i = true := by
      simpa only [Nat.mem_bitIndices, Nat.testBit_land, Bool.and_eq_true] using mem
    have ia := decode a ha i (Nat.mem_bitIndices.mpr bits.1)
    have ib := decode b hb i (Nat.mem_bitIndices.mpr bits.2)
    exact ⟨ia.1, eqa ▸ ia.2, erb ▸ ib.2⟩
  have imageSize : (ns.image site).card = ns.card := Finset.card_image_iff.mpr (by
    intro i hi j hj eq
    have same := distinctSites ⟨i, (info i hi).1⟩ ⟨j, (info j hj).1⟩ eq
    exact congrArg Fin.val same)
  have subset : ns.image site ⊆ common q r := by
    intro s hs
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hs
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (info i hi).2⟩
  calc
    6 ≤ ones 52 (a.2 &&& b.2) := allRows a ha b hb
    _ ≤ (a.2 &&& b.2).bitIndices.length := ones_le _ _
    _ = ns.card := (List.toFinset_card_of_nodup Nat.bitIndices_nodup).symm
    _ = (ns.image site).card := imageSize.symm
    _ ≤ (common q r).card := Finset.card_le_card subset

theorem good_outside (q r : Finset Point) (hq : q ∈ quadrangles singerLines3)
    (hr : r ∈ quadrangles singerLines3) (bad : Finset Site) (hb : bad.card ≤ 5) :
    ∃ s : Site, admissible q s ∧ admissible r s ∧ s ∉ bad := by
  have six := common_card q r hq hr
  have lt : bad.card < (common q r).card := by omega
  obtain ⟨s, hs, hb'⟩ := Finset.exists_mem_notMem_of_card_lt_card lt
  obtain ⟨hqs, hrs⟩ := (Finset.mem_filter.mp hs).2
  exact ⟨s, hqs, hrs, hb'⟩

set_option maxRecDepth 12000 in
theorem sharp : ∃ q ∈ quadrangles singerLines3, ∃ r ∈ quadrangles singerLines3,
    q ≠ r ∧ (common q r).card = 6 := by
  refine ⟨{0, 1, 2, 5}, ?_, {3, 6, 7, 11}, ?_, ?_, ?_⟩ <;> decide +kernel

open PEqualNP.CircuitLowerBounds PEqualNP.GenericRejection PEqualNP.CircuitMoves

def supportsSeven (c d : Circuit) (s : Site) : Prop :=
  ∃ (gate : (i : Fin 7) → Fin (c.size - i.val)) (wire : Fin 7 → ℕ),
    ∀ a ∈ [c, d], ∀ u v : Finset Point, s.1 ∉ u → s.2 ∉ v →
      ((List.finRange 7).foldl (fun b i => eraseGate 26 b (gate i).val (wire i)) a).eval
        (incidenceInput u v) = a.eval (incidenceInput u v)

noncomputable def badSites (c d : Circuit) : Finset Site := by
  classical
  exact Finset.univ.filter fun s => s.1 ∈ singerLines3 s.2 ∧ ¬ supportsSeven c d s

theorem seven_of_five_bad (c d : Circuit) (q r : Finset Point) (hq : q ∈ quadrangles singerLines3)
    (hr : r ∈ quadrangles singerLines3) (hb : (badSites c d).card ≤ 5) :
    ∃ p l : Point, p ∈ singerLines3 l ∧
      (∀ t ∈ [q, r], p ∉ t ∧ l ∉ missLines singerLines3 t) ∧ supportsSeven c d (p, l) := by
  classical
  obtain ⟨s, sq, sr, hn⟩ := good_outside q r hq hr (badSites c d) hb
  have good : supportsSeven c d s := by
    by_contra bad
    exact hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _, sq.1, bad⟩)
  refine ⟨s.1, s.2, sq.1, ?_, good⟩
  intro t ht
  simp only [List.mem_cons, List.mem_singleton] at ht
  rcases ht with h | h
  · simpa only [h] using sq.2
  · simpa only [h] using sr.2

end PEqualNP.Research.Quadrangle17742
