import PEqualNP.Defs
import Mathlib.Data.Nat.Bits

-- The three-by-three computation by pjscruggs in project discussion 12311
-- motivated the sharp bound. Each finite construction and the lower bound are proved below.

namespace PEqualNP.Outside.L_complement_three.Helpers.ThreeTableCatalogue
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents

def programs : Array (List ℕ × ℕ) := #[
  ([], 6),
  ([3], 6),
  ([4], 6),
  ([308, 6], 7),
  ([5], 6),
  ([309, 6], 7),
  ([325, 6], 7),
  ([], 0),
  ([19], 6),
  ([257, 54], 7),
  ([259, 276, 103], 8),
  ([257, 4, 54, 376], 9),
  ([259, 277, 103], 8),
  ([257, 5, 54, 376], 9),
  ([259, 276, 343, 104], 9),
  ([19, 262], 7),
  ([20], 6),
  ([3, 20, 359], 8),
  ([257, 70], 7),
  ([257, 3, 70, 376], 9),
  ([260, 277, 103], 8),
  ([260, 275, 343, 104], 9),
  ([257, 5, 70, 376], 9),
  ([20, 262], 7),
  ([308, 22], 7),
  ([257, 20, 54, 376], 9),
  ([257, 19, 70, 376], 9),
  ([257, 308, 103], 8),
  ([259, 277, 326, 120], 9),
  ([309, 6, 308, 24, 377], 10),
  ([325, 6, 308, 24, 377], 10),
  ([308, 22, 263], 8),
  ([21], 6),
  ([3, 21, 359], 8),
  ([4, 21, 359], 8),
  ([261, 275, 327, 104], 9),
  ([257, 86], 7),
  ([257, 3, 86, 376], 9),
  ([257, 4, 86, 376], 9),
  ([21, 262], 7),
  ([309, 22], 7),
  ([257, 21, 54, 376], 9),
  ([259, 276, 342, 120], 9),
  ([308, 6, 309, 24, 377], 10),
  ([257, 19, 86, 376], 9),
  ([257, 309, 103], 8),
  ([325, 6, 309, 24, 377], 10),
  ([309, 22, 263], 8),
  ([325, 22], 7),
  ([3, 325, 23, 360], 9),
  ([257, 21, 70, 376], 9),
  ([308, 6, 325, 24, 377], 10),
  ([257, 20, 86, 376], 9),
  ([309, 6, 325, 24, 377], 10),
  ([257, 325, 103], 8),
  ([325, 22, 263], 8),
  ([], 1),
  ([3, 278], 7),
  ([4, 278], 7),
  ([308, 6, 279], 8),
  ([5, 278], 7),
  ([309, 6, 279], 8),
  ([325, 6, 279], 8),
  ([257], 6),
  ([35], 6),
  ([258, 54], 7),
  ([259, 292, 103], 8),
  ([258, 4, 54, 376], 9),
  ([259, 293, 103], 8),
  ([258, 5, 54, 376], 9),
  ([259, 292, 343, 104], 9),
  ([35, 262], 7),
  ([274, 54], 7),
  ([], 3),
  ([259, 274, 327, 104], 9),
  ([4, 310], 7),
  ([259, 274, 343, 104], 9),
  ([5, 310], 7),
  ([259, 338, 327, 280, 105], 10),
  ([259], 6),
  ([275, 292, 103], 8),
  ([258, 275, 326, 120], 9),
  ([257, 35, 70, 376], 9),
  ([257, 70, 258, 56, 377], 10),
  ([5, 20, 50, 376, 361], 10),
  ([5, 20, 258, 56, 377, 362], 11),
  ([5, 50, 257, 72, 377, 362], 11),
  ([275, 292, 103, 264], 9),
  ([274, 20, 54, 376], 9),
  ([20, 310], 7),
  ([257, 70, 274, 56, 377], 10),
  ([257, 70, 311], 8),
  ([5, 20, 274, 56, 377, 362], 11),
  ([260, 277, 103, 312], 9),
  ([5, 257, 71, 274, 57, 394, 363], 12),
  ([259, 20, 359], 8),
  ([275, 293, 103], 8),
  ([258, 275, 342, 120], 9),
  ([4, 21, 50, 376, 361], 10),
  ([4, 21, 258, 56, 377, 362], 11),
  ([257, 35, 86, 376], 9),
  ([257, 86, 258, 56, 377], 10),
  ([4, 50, 257, 88, 377, 362], 11),
  ([275, 293, 103, 264], 9),
  ([274, 21, 54, 376], 9),
  ([21, 310], 7),
  ([4, 21, 274, 56, 377, 362], 11),
  ([4, 21, 310, 376], 9),
  ([257, 86, 274, 56, 377], 10),
  ([257, 86, 311], 8),
  ([4, 257, 87, 274, 57, 394, 363], 12),
  ([259, 21, 359], 8),
  ([275, 292, 343, 104], 9),
  ([275, 338, 327, 264, 105], 10),
  ([4, 50, 325, 24, 377, 362], 11),
  ([4, 275, 338, 328, 265, 122, 363], 12),
  ([5, 50, 325, 24, 377, 362], 11),
  ([5, 275, 338, 328, 265, 122, 363], 12),
  ([50, 257, 325, 120, 361], 10),
  ([50, 325, 23, 360, 265], 10),
  ([35, 278], 7),
  ([275], 6),
  ([259, 292, 103, 280], 9),
  ([4, 275, 359], 8),
  ([259, 293, 103, 280], 9),
  ([5, 275, 359], 8),
  ([50, 325, 7, 360, 281], 10),
  ([257, 310], 7),
  ([36], 6),
  ([3, 36, 359], 8),
  ([258, 70], 7),
  ([258, 3, 70, 376], 9),
  ([260, 293, 103], 8),
  ([260, 291, 343, 104], 9),
  ([258, 5, 70, 376], 9),
  ([36, 262], 7),
  ([19, 36, 359], 8),
  ([257, 291, 326, 120], 9),
  ([258, 19, 70, 376], 9),
  ([257, 54, 258, 72, 377], 10),
  ([5, 19, 66, 376, 361], 10),
  ([5, 66, 257, 56, 377, 362], 11),
  ([5, 19, 258, 72, 377, 362], 11),
  ([19, 262, 36, 376], 9),
  ([274, 70], 7),
  ([3, 274, 71, 360], 9),
  ([], 4),
  ([3, 326], 7),
  ([260, 274, 343, 104], 9),
  ([260, 338, 311, 280, 105], 10),
  ([5, 326], 7),
  ([260], 6),
  ([274, 19, 70, 376], 9),
  ([257, 54, 274, 72, 377], 10),
  ([19, 326], 7),
  ([257, 54, 327], 8),
  ([5, 19, 274, 72, 377, 362], 11),
  ([5, 257, 55, 274, 73, 394, 363], 12),
  ([259, 277, 103, 328], 9),
  ([260, 19, 359], 8),
  ([276, 293, 103], 8),
  ([3, 21, 66, 376, 361], 10),
  ([258, 276, 342, 120], 9),
  ([3, 21, 258, 72, 377, 362], 11),
  ([257, 36, 86, 376], 9),
  ([3, 66, 257, 88, 377, 362], 11),
  ([257, 86, 258, 72, 377], 10),
  ([276, 293, 103, 264], 9),
  ([276, 291, 343, 104], 9),
  ([3, 66, 309, 24, 377, 362], 11),
  ([276, 338, 311, 264, 105], 10),
  ([3, 276, 338, 312, 265, 122, 363], 12),
  ([5, 66, 309, 24, 377, 362], 11),
  ([66, 257, 309, 120, 361], 10),
  ([5, 276, 338, 312, 265, 122, 363], 12),
  ([66, 309, 23, 360, 265], 10),
  ([274, 21, 70, 376], 9),
  ([3, 21, 274, 72, 377, 362], 11),
  ([21, 326], 7),
  ([3, 21, 326, 376], 9),
  ([257, 86, 274, 72, 377], 10),
  ([3, 257, 87, 274, 73, 394, 363], 12),
  ([257, 86, 327], 8),
  ([260, 21, 359], 8),
  ([36, 278], 7),
  ([3, 278, 36, 376], 9),
  ([276], 6),
  ([3, 276, 359], 8),
  ([260, 293, 103, 280], 9),
  ([66, 309, 7, 360, 281], 10),
  ([5, 276, 359], 8),
  ([257, 326], 7),
  ([308, 38], 7),
  ([258, 36, 54, 376], 9),
  ([258, 35, 70, 376], 9),
  ([258, 308, 103], 8),
  ([259, 293, 326, 120], 9),
  ([309, 6, 308, 40, 377], 10),
  ([325, 6, 308, 40, 377], 10),
  ([308, 38, 263], 8),
  ([274, 36, 54, 376], 9),
  ([36, 310], 7),
  ([274, 54, 258, 72, 377], 10),
  ([258, 70, 311], 8),
  ([5, 19, 308, 40, 377, 362], 11),
  ([260, 293, 103, 312], 9),
  ([5, 274, 55, 258, 73, 394, 363], 12),
  ([259, 36, 359], 8),
  ([274, 35, 70, 376], 9),
  ([258, 54, 274, 72, 377], 10),
  ([35, 326], 7),
  ([258, 54, 327], 8),
  ([5, 20, 308, 40, 377, 362], 11),
  ([5, 258, 55, 274, 73, 394, 363], 12),
  ([259, 293, 103, 328], 9),
  ([260, 35, 359], 8),
  ([274, 308, 103], 8),
  ([274, 70, 311], 8),
  ([274, 54, 327], 8),
  ([308], 6),
  ([5, 308, 274, 120, 361], 10),
  ([5, 274, 71, 360, 313], 10),
  ([5, 274, 55, 360, 329], 10),
  ([259, 326], 7),
  ([275, 293, 326, 120], 9),
  ([3, 21, 308, 40, 377, 362], 11),
  ([4, 21, 308, 40, 377, 362], 11),
  ([21, 308, 258, 120, 361], 10),
  ([338, 308, 279, 264, 105], 10),
  ([3, 338, 308, 280, 265, 122, 363], 12),
  ([4, 338, 308, 280, 265, 122, 363], 12),
  ([21, 308, 39, 360, 265], 10),
  ([309, 22, 308, 40, 377], 10),
  ([276, 293, 103, 312], 9),
  ([4, 309, 23, 308, 41, 394, 363], 12),
  ([21, 258, 71, 360, 313], 10),
  ([5, 309, 23, 308, 41, 394, 363], 12),
  ([66, 257, 87, 360, 313], 10),
  ([259, 276, 293, 103, 359, 138, 411], 12),
  ([21, 66, 359, 312, 265], 10),
  ([325, 22, 308, 40, 377], 10),
  ([3, 325, 23, 308, 41, 394, 363], 12),
  ([275, 293, 103, 328], 9),
  ([21, 258, 55, 360, 329], 10),
  ([5, 325, 23, 308, 41, 394, 363], 12),
  ([260, 275, 293, 103, 359, 138, 411], 12),
  ([50, 257, 87, 360, 329], 10),
  ([21, 50, 359, 328, 265], 10),
  ([308, 38, 279], 8),
  ([275, 36, 359], 8),
  ([276, 35, 359], 8),
  ([275, 326], 7),
  ([5, 308, 39, 360, 281], 10),
  ([5, 66, 359, 312, 281], 10),
  ([5, 50, 359, 328, 281], 10),
  ([257, 308, 359], 8),
  ([37], 6),
  ([3, 37, 359], 8),
  ([4, 37, 359], 8),
  ([261, 291, 327, 104], 9),
  ([258, 86], 7),
  ([258, 3, 86, 376], 9),
  ([258, 4, 86, 376], 9),
  ([37, 262], 7),
  ([19, 37, 359], 8),
  ([257, 291, 342, 120], 9),
  ([4, 19, 82, 376, 361], 10),
  ([4, 82, 257, 56, 377, 362], 11),
  ([258, 19, 86, 376], 9),
  ([257, 54, 258, 88, 377], 10),
  ([4, 19, 258, 88, 377, 362], 11),
  ([19, 262, 37, 376], 9),
  ([20, 37, 359], 8),
  ([3, 20, 82, 376, 361], 10),
  ([257, 292, 342, 120], 9),
  ([3, 82, 257, 72, 377, 362], 11),
  ([258, 20, 86, 376], 9),
  ([3, 20, 258, 88, 377, 362], 11),
  ([257, 70, 258, 88, 377], 10),
  ([20, 262, 37, 376], 9),
  ([277, 291, 327, 104], 9),
  ([3, 82, 308, 24, 377, 362], 11),
  ([4, 82, 308, 24, 377, 362], 11),
  ([82, 257, 308, 120, 361], 10),
  ([277, 322, 311, 264, 105], 10),
  ([3, 277, 322, 312, 265, 122, 363], 12),
  ([4, 277, 322, 312, 265, 122, 363], 12),
  ([82, 308, 23, 360, 265], 10),
  ([274, 86], 7),
  ([3, 274, 87, 360], 9),
  ([4, 274, 87, 360], 9),
  ([261, 322, 311, 280, 105], 10),
  ([], 5),
  ([3, 342], 7),
  ([4, 342], 7),
  ([261], 6),
  ([274, 19, 86, 376], 9),
  ([257, 54, 274, 88, 377], 10),
  ([4, 19, 274, 88, 377, 362], 11),
  ([4, 257, 55, 274, 89, 394, 363], 12),
  ([19, 342], 7),
  ([257, 54, 343], 8),
  ([259, 276, 103, 344], 9),
  ([261, 19, 359], 8),
  ([274, 20, 86, 376], 9),
  ([3, 20, 274, 88, 377, 362], 11),
  ([257, 70, 274, 88, 377], 10),
  ([3, 257, 71, 274, 89, 394, 363], 12),
  ([20, 342], 7),
  ([3, 20, 342, 376], 9),
  ([257, 70, 343], 8),
  ([261, 20, 359], 8),
  ([37, 278], 7),
  ([3, 278, 37, 376], 9),
  ([4, 278, 37, 376], 9),
  ([82, 308, 7, 360, 281], 10),
  ([277], 6),
  ([3, 277, 359], 8),
  ([4, 277, 359], 8),
  ([257, 342], 7),
  ([309, 38], 7),
  ([258, 37, 54, 376], 9),
  ([259, 292, 342, 120], 9),
  ([308, 6, 309, 40, 377], 10),
  ([258, 35, 86, 376], 9),
  ([258, 309, 103], 8),
  ([325, 6, 309, 40, 377], 10),
  ([309, 38, 263], 8),
  ([274, 37, 54, 376], 9),
  ([37, 310], 7),
  ([4, 19, 309, 40, 377, 362], 11),
  ([4, 37, 310, 376], 9),
  ([274, 54, 258, 88, 377], 10),
  ([258, 86, 311], 8),
  ([4, 274, 55, 258, 89, 394, 363], 12),
  ([259, 37, 359], 8),
  ([275, 292, 342, 120], 9),
  ([3, 20, 309, 40, 377, 362], 11),
  ([322, 309, 279, 264, 105], 10),
  ([3, 322, 309, 280, 265, 122, 363], 12),
  ([5, 20, 309, 40, 377, 362], 11),
  ([20, 309, 258, 120, 361], 10),
  ([5, 322, 309, 280, 265, 122, 363], 12),
  ([20, 309, 39, 360, 265], 10),
  ([308, 22, 309, 40, 377], 10),
  ([20, 37, 310, 376], 9),
  ([4, 308, 23, 309, 41, 394, 363], 12),
  ([82, 257, 71, 360, 313], 10),
  ([5, 308, 23, 309, 41, 394, 363], 12),
  ([20, 258, 87, 360, 313], 10),
  ([259, 277, 292, 103, 359, 138, 411], 12),
  ([20, 82, 359, 312, 265], 10),
  ([274, 35, 86, 376], 9),
  ([258, 54, 274, 88, 377], 10),
  ([4, 21, 309, 40, 377, 362], 11),
  ([4, 258, 55, 274, 89, 394, 363], 12),
  ([35, 342], 7),
  ([258, 54, 343], 8),
  ([259, 292, 103, 344], 9),
  ([261, 35, 359], 8),
  ([274, 309, 103], 8),
  ([274, 86, 311], 8),
  ([4, 309, 274, 120, 361], 10),
  ([4, 274, 87, 360, 313], 10),
  ([274, 54, 343], 8),
  ([309], 6),
  ([4, 274, 55, 360, 345], 10),
  ([259, 342], 7),
  ([325, 22, 309, 40, 377], 10),
  ([3, 325, 23, 309, 41, 394, 363], 12),
  ([4, 325, 23, 309, 41, 394, 363], 12),
  ([261, 275, 292, 103, 359, 138, 411], 12),
  ([275, 292, 103, 344], 9),
  ([20, 258, 55, 360, 345], 10),
  ([50, 257, 71, 360, 345], 10),
  ([20, 50, 359, 344, 265], 10),
  ([309, 38, 279], 8),
  ([275, 37, 359], 8),
  ([4, 309, 39, 360, 281], 10),
  ([4, 82, 359, 312, 281], 10),
  ([277, 35, 359], 8),
  ([275, 342], 7),
  ([4, 50, 359, 344, 281], 10),
  ([257, 309, 359], 8),
  ([325, 38], 7),
  ([3, 325, 39, 360], 9),
  ([258, 37, 70, 376], 9),
  ([308, 6, 325, 40, 377], 10),
  ([258, 36, 86, 376], 9),
  ([309, 6, 325, 40, 377], 10),
  ([258, 325, 103], 8),
  ([325, 38, 263], 8),
  ([19, 325, 39, 360], 9),
  ([306, 325, 279, 264, 105], 10),
  ([4, 19, 325, 40, 377, 362], 11),
  ([4, 306, 325, 280, 265, 122, 363], 12),
  ([5, 19, 325, 40, 377, 362], 11),
  ([5, 306, 325, 280, 265, 122, 363], 12),
  ([19, 325, 258, 120, 361], 10),
  ([19, 325, 39, 360, 265], 10),
  ([274, 37, 70, 376], 9),
  ([3, 20, 325, 40, 377, 362], 11),
  ([37, 326], 7),
  ([3, 37, 326, 376], 9),
  ([274, 70, 258, 88, 377], 10),
  ([3, 274, 71, 258, 89, 394, 363], 12),
  ([258, 86, 327], 8),
  ([260, 37, 359], 8),
  ([308, 22, 325, 40, 377], 10),
  ([3, 308, 23, 325, 41, 394, 363], 12),
  ([19, 37, 326, 376], 9),
  ([82, 257, 55, 360, 329], 10),
  ([5, 308, 23, 325, 41, 394, 363], 12),
  ([260, 277, 291, 103, 359, 138, 411], 12),
  ([19, 258, 87, 360, 329], 10),
  ([19, 82, 359, 328, 265], 10),
  ([274, 36, 86, 376], 9),
  ([3, 21, 325, 40, 377, 362], 11),
  ([258, 70, 274, 88, 377], 10),
  ([3, 258, 71, 274, 89, 394, 363], 12),
  ([36, 342], 7),
  ([3, 36, 342, 376], 9),
  ([258, 70, 343], 8),
  ([261, 36, 359], 8),
  ([309, 22, 325, 40, 377], 10),
  ([3, 309, 23, 325, 41, 394, 363], 12),
  ([4, 309, 23, 325, 41, 394, 363], 12),
  ([261, 276, 291, 103, 359, 138, 411], 12),
  ([19, 36, 342, 376], 9),
  ([66, 257, 55, 360, 345], 10),
  ([19, 258, 71, 360, 345], 10),
  ([19, 66, 359, 344, 265], 10),
  ([274, 325, 103], 8),
  ([3, 325, 274, 120, 361], 10),
  ([274, 86, 327], 8),
  ([3, 274, 87, 360, 329], 10),
  ([274, 70, 343], 8),
  ([3, 274, 71, 360, 345], 10),
  ([325], 6),
  ([260, 342], 7),
  ([325, 38, 279], 8),
  ([3, 325, 39, 360, 281], 10),
  ([276, 37, 359], 8),
  ([3, 82, 359, 328, 281], 10),
  ([277, 36, 359], 8),
  ([3, 66, 359, 344, 281], 10),
  ([276, 342], 7),
  ([257, 325, 359], 8),
  ([], 2),
  ([3, 294], 7),
  ([4, 294], 7),
  ([308, 6, 295], 8),
  ([5, 294], 7),
  ([309, 6, 295], 8),
  ([325, 6, 295], 8),
  ([258], 6),
  ([19, 294], 7),
  ([291], 6),
  ([259, 276, 103, 296], 9),
  ([4, 291, 359], 8),
  ([259, 277, 103, 296], 9),
  ([5, 291, 359], 8),
  ([19, 325, 7, 360, 297], 10),
  ([258, 310], 7),
  ([20, 294], 7),
  ([3, 20, 294, 376], 9),
  ([292], 6),
  ([3, 292, 359], 8),
  ([260, 277, 103, 296], 9),
  ([20, 309, 7, 360, 297], 10),
  ([5, 292, 359], 8),
  ([258, 326], 7),
  ([308, 22, 295], 8),
  ([20, 291, 359], 8),
  ([19, 292, 359], 8),
  ([291, 326], 7),
  ([5, 308, 23, 360, 297], 10),
  ([5, 20, 359, 296, 313], 10),
  ([5, 19, 359, 296, 329], 10),
  ([258, 308, 359], 8),
  ([21, 294], 7),
  ([3, 21, 294, 376], 9),
  ([4, 21, 294, 376], 9),
  ([21, 308, 7, 360, 297], 10),
  ([293], 6),
  ([3, 293, 359], 8),
  ([4, 293, 359], 8),
  ([258, 342], 7),
  ([309, 22, 295], 8),
  ([21, 291, 359], 8),
  ([4, 309, 23, 360, 297], 10),
  ([4, 21, 359, 296, 313], 10),
  ([19, 293, 359], 8),
  ([291, 342], 7),
  ([4, 19, 359, 296, 345], 10),
  ([258, 309, 359], 8),
  ([325, 22, 295], 8),
  ([3, 325, 23, 360, 297], 10),
  ([21, 292, 359], 8),
  ([3, 21, 359, 296, 329], 10),
  ([20, 293, 359], 8),
  ([3, 20, 359, 296, 345], 10),
  ([292, 342], 7),
  ([258, 325, 359], 8),
  ([274], 6),
  ([274, 310], 7),
  ([274, 326], 7),
  ([274, 308, 359], 8),
  ([274, 342], 7),
  ([274, 309, 359], 8),
  ([274, 325, 359], 8),
  ([512], 6)]

def gate (t : ℕ) : Gate :=
  if t = 512 then ⟨.and, []⟩
  else ⟨if t < 256 then .and else .or, [t % 256 / 16, t % 16]⟩

def fromProgram (p : List ℕ × ℕ) : Circuit where
  gates := p.1.map gate
  output := p.2

def circuit (m : ℕ) : Circuit := fromProgram ((programs[m]?).getD ([], 0))

def graph (m : ℕ) (u v : Fin 3) : Bool := m.testBit (3 * u.val + v.val)

theorem allowed (p : List ℕ) (g : Gate) (hg : g ∈ p.map gate) :
    g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2 := by
  obtain ⟨t, _, rfl⟩ := List.mem_map.mp hg
  by_cases a : t = 512 <;> by_cases b : t < 256 <;> simp [gate, a, b]

theorem mono_program (p : List ℕ × ℕ) : Monotone2 (fromProgram p) :=
  fun g hg => allowed p.1 g hg

set_option maxRecDepth 30000 in
theorem monotone (m : ℕ) : Monotone2 (circuit m) :=
  mono_program ((programs[m]?).getD ([], 0))

def readsEarlier (C : Circuit) : Bool := (List.range C.gates.length).all fun j =>
  (gateAt C j).inputs.all fun i => decide (i < 6 + j)

theorem earlier_sound (C : Circuit) (h : readsEarlier C = true) : ReadsBack 6 C := by
  intro j hj i hi
  have hh := (List.all_eq_true.mp h) j (List.mem_range.mpr hj)
  exact of_decide_eq_true ((List.all_eq_true.mp hh) i hi)

def valid (m : ℕ) : Bool := readsEarlier (circuit m) &&
  decide ((circuit m).size ≤ 7) && decide (Represents (graph m) (circuit m))

set_option maxRecDepth 150000 in
set_option maxHeartbeats 9000000 in
theorem block0 : ∀ x : Fin 32, valid (0 + x.val) = true := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 9000000 in
theorem block1 : ∀ x : Fin 32, valid (32 + x.val) = true := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 9000000 in
theorem block2 : ∀ x : Fin 32, valid (64 + x.val) = true := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 9000000 in
theorem block3 : ∀ x : Fin 32, valid (96 + x.val) = true := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 9000000 in
theorem block4 : ∀ x : Fin 32, valid (128 + x.val) = true := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 9000000 in
theorem block5 : ∀ x : Fin 32, valid (160 + x.val) = true := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 9000000 in
theorem block6 : ∀ x : Fin 32, valid (192 + x.val) = true := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 9000000 in
theorem block7 : ∀ x : Fin 32, valid (224 + x.val) = true := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 9000000 in
theorem block8 : ∀ x : Fin 32, valid (256 + x.val) = true := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 9000000 in
theorem block9 : ∀ x : Fin 32, valid (288 + x.val) = true := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 9000000 in
theorem block10 : ∀ x : Fin 32, valid (320 + x.val) = true := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 9000000 in
theorem block11 : ∀ x : Fin 32, valid (352 + x.val) = true := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 9000000 in
theorem block12 : ∀ x : Fin 32, valid (384 + x.val) = true := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 9000000 in
theorem block13 : ∀ x : Fin 32, valid (416 + x.val) = true := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 9000000 in
theorem block14 : ∀ x : Fin 32, valid (448 + x.val) = true := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 9000000 in
theorem block15 : ∀ x : Fin 32, valid (480 + x.val) = true := by decide +kernel

theorem checked (m : Fin 512) : valid m.val = true := by
  let x : Fin 32 := ⟨m.val % 32, Nat.mod_lt _ (by decide)⟩
  have hx : x.val = m.val % 32 := rfl
  have hm := m.isLt
  have blocks (b : Fin 16) : ∀ y : Fin 32, valid (32 * b.val + y.val) = true := by
    fin_cases b
    · exact block0
    · exact block1
    · exact block2
    · exact block3
    · exact block4
    · exact block5
    · exact block6
    · exact block7
    · exact block8
    · exact block9
    · exact block10
    · exact block11
    · exact block12
    · exact block13
    · exact block14
    · exact block15

  have eqn : 32 * (m.val / 32) + x.val = m.val := by omega
  exact eqn ▸ blocks ⟨m.val / 32, by omega⟩ x

theorem witness (m : Fin 512) : ∃ C : Circuit,
    Monotone2 C ∧ ReadsBack 6 C ∧ C.size ≤ 7 ∧ Represents (graph m.val) C := by
  have h := checked m
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨circuit m.val, monotone _, earlier_sound _ h.1.1, h.1.2, h.2⟩

end PEqualNP.Outside.L_complement_three.Helpers.ThreeTableCatalogue

namespace PEqualNP.Outside.L_complement_three.Helpers.RequiredInputs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def value (g : Gate) (x : List Bool) : Bool :=
  g.op.eval (g.inputs.map fun i => x.getD i false)

def run (gs : List Gate) (x : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [value g w]) x

def before (n : ℕ) (g : Gate) (S : Finset ℕ) : Finset ℕ :=
  if n ∈ S then S.erase n ∪ g.inputs.toFinset else S

def needed (n : ℕ) : List Gate → Finset ℕ → Finset ℕ
  | [], S => S
  | g :: gs, S => before n g (needed (n + 1) gs S)

theorem before_bound (n : ℕ) (g : Gate) (S : Finset ℕ) (h : g.inputs.length ≤ 2) :
    (before n g S).card ≤ S.card + 1 := by
  by_cases hn : n ∈ S
  · simp only [before, hn, ↓reduceIte]
    have hu := Finset.card_union_le (S.erase n) g.inputs.toFinset
    have he := Finset.card_erase_add_one hn
    have hl := List.toFinset_card_le g.inputs
    omega
  · simp [before, hn]

theorem needed_bound (n : ℕ) (gs : List Gate) (S : Finset ℕ)
    (h : ∀ g ∈ gs, g.inputs.length ≤ 2) :
    (needed n gs S).card ≤ S.card + gs.length := by
  induction gs generalizing n with
  | nil => simp [needed]
  | cons g gs ih =>
    have tail := ih (n + 1) (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have front := before_bound n g (needed (n + 1) gs S) (h g (by simp))
    simp only [needed, List.length_cons]
    omega

def Ordered (S : Finset ℕ) (x y : List Bool) : Prop :=
  ∀ i ∈ S, x.getD i false = true → y.getD i false = true

theorem gate_ordered (g : Gate) (hg : g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp))
    (x y : List Bool) (h : Ordered g.inputs.toFinset x y) :
    value g x = true → value g y = true := by
  rcases Set.mem_insert_iff.mp hg with hand | hor
  · simp only [value, hand, GateOp.eval, List.all_map, Function.comp_apply, id_eq,
      List.all_eq_true]
    intro ha i hi
    exact h i (List.mem_toFinset.mpr hi) (ha i hi)
  · have ho : g.op = GateOp.or := hor
    simp only [value, ho, GateOp.eval, List.any_map, Function.comp_apply, id_eq,
      List.any_eq_true]
    rintro ⟨i, hi, hx⟩
    exact ⟨i, hi, h i (List.mem_toFinset.mpr hi) hx⟩

theorem read_snoc (x : List Bool) (a : Bool) (i : ℕ) :
    (x ++ [a]).getD i false = if i = x.length then a else x.getD i false := by
  by_cases he : i = x.length
  · subst i
    simp
  · simp only [if_neg he]
    by_cases hl : i < x.length
    · exact List.getD_append _ _ _ _ hl
    · rw [List.getD_eq_default, List.getD_eq_default]
      · omega
      · simp only [List.length_append, List.length_cons, List.length_nil]
        omega

theorem one_step (x y : List Bool) (len : x.length = y.length) (g : Gate)
    (hg : g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp)) (S : Finset ℕ)
    (hin : Ordered (before x.length g S) x y) :
    Ordered S (x ++ [value g x]) (y ++ [value g y]) := by
  intro i hi
  rw [read_snoc, read_snoc, ← len]
  by_cases he : i = x.length
  · subst i
    simp only [ite_true, eq_self]
    apply gate_ordered g hg
    intro j hj
    exact hin j (by simp only [before, if_pos hi]; exact Finset.mem_union_right _ hj)
  · simp only [if_neg he]
    apply hin i
    by_cases hp : x.length ∈ S
    · simp only [before, if_pos hp]
      exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨he, hi⟩)
    · simpa [before, hp] using hi

theorem run_ordered (gs : List Gate) (x y : List Bool) (len : x.length = y.length)
    (hgs : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp))
    (S : Finset ℕ) (hin : Ordered (needed x.length gs S) x y) :
    Ordered S (run gs x) (run gs y) := by
  induction gs generalizing x y with
  | nil => exact hin
  | cons g gs ih =>
    apply ih (x ++ [value g x]) (y ++ [value g y]) (by simp [len])
      (fun z hz => hgs z (List.mem_cons_of_mem _ hz))
    simpa only [List.length_append, List.length_singleton] using
      one_step x y len g (hgs g (by simp)) (needed (x.length + 1) gs S) hin

theorem support (n : ℕ) (C : Circuit) (hC : Monotone2 C) :
    ∃ S : Finset ℕ, S.card ≤ C.size + 1 ∧ ∀ x y : List Bool,
      x.length = n → y.length = n → Ordered S x y → C.eval x = true → C.eval y = true := by
  refine ⟨needed n C.gates {C.output}, ?_, ?_⟩
  · simpa [Circuit.size, Nat.add_comm] using
      needed_bound n C.gates {C.output} fun g hg => (hC g hg).2
  · intro x y hx hy hin
    have h := run_ordered C.gates x y (hx.trans hy.symm) (fun g hg => (hC g hg).1)
      {C.output} (by simpa [hx] using hin)
    exact h C.output (by simp)

end PEqualNP.Outside.L_complement_three.Helpers.RequiredInputs

namespace PEqualNP.Outside.L_complement_three.Helpers.ThreeMask
open PEqualNP.Outside.L_complement_three.Helpers.ThreeTableCatalogue

def pack : List Bool → ℕ
  | [] => 0
  | b :: bs => Nat.bit b (pack bs)

theorem pack_lt (l : List Bool) : pack l < 2 ^ l.length := by
  induction l with
  | nil => decide
  | cons b bs ih =>
    have h := Nat.bit_lt_bit b false ih
    simpa only [pack, List.length_cons, Nat.pow_succ, Nat.bit_false, Nat.mul_comm] using h

theorem pack_bit (l : List Bool) (i : ℕ) : (pack l).testBit i = l.getD i false := by
  induction l generalizing i with
  | nil => simp [pack, List.getD]
  | cons b bs ih =>
    cases i with
    | zero => simp [pack, Nat.testBit_bit_zero, List.getD]
    | succ i => simpa [pack, Nat.testBit_bit_succ, List.getD] using ih i

def bits (G : Fin 3 → Fin 3 → Bool) : List Bool :=
  List.ofFn (fun i : Fin 9 => G ⟨i.val / 3, by omega⟩ ⟨i.val % 3, by omega⟩)

theorem mask_of (G : Fin 3 → Fin 3 → Bool) : ∃ m : Fin 512, graph m.val = G := by
  have len : (bits G).length = 9 := by simp [bits]
  have small : pack (bits G) < 512 := by simpa [len] using pack_lt (bits G)
  refine ⟨⟨pack (bits G), small⟩, ?_⟩
  funext u v
  change (pack (bits G)).testBit (3 * u.val + v.val) = G u v
  rw [pack_bit, List.getD_eq_getElem (bits G) false (by have := u.isLt; have := v.isLt; omega)]
  simp only [bits, List.getElem_ofFn]
  congr 1
  · apply Fin.ext
    change (3 * u.val + v.val) / 3 = u.val
    have := v.isLt
    omega
  · apply Fin.ext
    change (3 * u.val + v.val) % 3 = v.val
    have := v.isLt
    omega

end PEqualNP.Outside.L_complement_three.Helpers.ThreeMask

namespace PEqualNP.Outside.L_complement_three.Helpers.ComplementCosts
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open PEqualNP.Outside.L_complement_three.Helpers.ThreeTableCatalogue

def forced (G : Fin 3 → Fin 3 → Bool) : Finset ℕ :=
  ((Finset.univ.filter (fun u : Fin 3 => ∃ v t, G u v = true ∧ G t v = false)).image Fin.val) ∪
  ((Finset.univ.filter (fun v : Fin 3 => ∃ u t, G u v = true ∧ G u t = false)).image
    (fun v : Fin 3 => 3 + v.val))

def fits (m : ℕ) : Bool :=
  decide ((circuit (511 - m)).size ≤ (forced (graph m)).card - 1 + 2)

set_option maxRecDepth 150000 in
set_option maxHeartbeats 10000000 in
theorem cost0 : ∀ x : Fin 32, fits (0 + x.val) = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 10000000 in
theorem cost1 : ∀ x : Fin 32, fits (32 + x.val) = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 10000000 in
theorem cost2 : ∀ x : Fin 32, fits (64 + x.val) = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 10000000 in
theorem cost3 : ∀ x : Fin 32, fits (96 + x.val) = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 10000000 in
theorem cost4 : ∀ x : Fin 32, fits (128 + x.val) = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 10000000 in
theorem cost5 : ∀ x : Fin 32, fits (160 + x.val) = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 10000000 in
theorem cost6 : ∀ x : Fin 32, fits (192 + x.val) = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 10000000 in
theorem cost7 : ∀ x : Fin 32, fits (224 + x.val) = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 10000000 in
theorem cost8 : ∀ x : Fin 32, fits (256 + x.val) = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 10000000 in
theorem cost9 : ∀ x : Fin 32, fits (288 + x.val) = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 10000000 in
theorem cost10 : ∀ x : Fin 32, fits (320 + x.val) = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 10000000 in
theorem cost11 : ∀ x : Fin 32, fits (352 + x.val) = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 10000000 in
theorem cost12 : ∀ x : Fin 32, fits (384 + x.val) = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 10000000 in
theorem cost13 : ∀ x : Fin 32, fits (416 + x.val) = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 10000000 in
theorem cost14 : ∀ x : Fin 32, fits (448 + x.val) = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 10000000 in
theorem cost15 : ∀ x : Fin 32, fits (480 + x.val) = true := by decide +kernel

theorem fits_all (m : Fin 512) : fits m.val = true := by
  let x : Fin 32 := ⟨m.val % 32, Nat.mod_lt _ (by decide)⟩
  have hx : x.val = m.val % 32 := rfl
  have hm := m.isLt
  have blocks (b : Fin 16) : ∀ y : Fin 32, fits (32 * b.val + y.val) = true := by
    fin_cases b
    · exact cost0
    · exact cost1
    · exact cost2
    · exact cost3
    · exact cost4
    · exact cost5
    · exact cost6
    · exact cost7
    · exact cost8
    · exact cost9
    · exact cost10
    · exact cost11
    · exact cost12
    · exact cost13
    · exact cost14
    · exact cost15
  have eqn : 32 * (m.val / 32) + x.val = m.val := by omega
  exact eqn ▸ blocks ⟨m.val / 32, by omega⟩ x

set_option maxRecDepth 150000 in
set_option maxHeartbeats 10000000 in
theorem flip (m : Fin 512) : ∀ u v : Fin 3,
    graph (511 - m.val) u v = !(graph m.val u v) := by
  revert m
  decide +kernel

end PEqualNP.Outside.L_complement_three.Helpers.ComplementCosts

namespace PEqualNP.Outside.L_complement_three.Helpers.ComplementThree

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
open PEqualNP.Represents PEqualNP.Outside.L_complement_three.Helpers.RequiredInputs PEqualNP.Outside.L_complement_three.Helpers.ThreeTableCatalogue
open PEqualNP.Outside.L_complement_three.Helpers.ComplementCosts PEqualNP.Outside.L_complement_three.Helpers.ThreeMask

theorem cell_bits : ∀ (u v : Fin 3) (i : Fin 6),
    (oneEach u v).getD i false = decide (i.val = u.val ∨ i.val = 3 + v.val) := by
  decide +kernel

theorem cell_wire (u v : Fin 3) (i : ℕ) :
    (oneEach u v).getD i false = true ↔ i = u.val ∨ i = 3 + v.val := by
  by_cases hi : i < 6
  · have h := cell_bits u v ⟨i, hi⟩
    simpa only [h, decide_eq_true_eq] 
  · have hu := u.isLt
    have hv := v.isLt
    have hout : (oneEach u v).length ≤ i := by simp [oneEach]; omega
    rw [List.getD_eq_default _ _ hout]
    simp only [Bool.false_eq_true, false_iff, not_or]
    omega

theorem forced_bound (G : Fin 3 → Fin 3 → Bool) (C : Circuit) (hC : Monotone2 C)
    (model : Represents G C) : (forced G).card ≤ C.size + 1 := by
  obtain ⟨S, hcard, ordered⟩ := support 6 C hC
  refine le_trans (Finset.card_le_card (show forced G ⊆ S from ?_)) hcard
  intro i hi
  by_contra missing
  obtain hr | hc := Finset.mem_union.mp hi
  · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨v, t, hon, hoff⟩ := (Finset.mem_filter.mp hu).2
    have hx : Ordered S (oneEach u v) (oneEach t v) := by
      intro k hk hv
      apply (cell_wire t v k).mpr
      rcases (cell_wire u v k).mp hv with he | he
      · exact False.elim (missing (he ▸ hk))
      · exact Or.inr he
    have hy := ordered _ _ (by simp [oneEach]) (by simp [oneEach]) hx
    rw [model, model, hon, hoff] at hy
    exact Bool.noConfusion (hy rfl)
  · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨u, t, hon, hoff⟩ := (Finset.mem_filter.mp hv).2
    have hx : Ordered S (oneEach u v) (oneEach u t) := by
      intro k hk hv
      apply (cell_wire u t k).mpr
      rcases (cell_wire u v k).mp hv with he | he
      · exact Or.inl he
      · exact False.elim (missing (he ▸ hk))
    have hy := ordered _ _ (by simp [oneEach]) (by simp [oneEach]) hx
    rw [model, model, hon, hoff] at hy
    exact Bool.noConfusion (hy rfl)

/-- Every 3 by 3 graph represented using s monotone fan-in-two gates has a
    representation of its complement using at most s + 2 such gates. -/
theorem complement (s : ℕ) (G : Fin 3 → Fin 3 → Bool)
    (h : ∃ C : Circuit, Monotone2 C ∧ ReadsBack 6 C ∧ C.size ≤ s ∧ Represents G C) :
    ∃ D : Circuit, Monotone2 D ∧ ReadsBack 6 D ∧ D.size ≤ s + 2 ∧
      Represents (fun u v => !(G u v)) D := by
  obtain ⟨m, rfl⟩ := mask_of G
  obtain ⟨C, hC, _, hsize, model⟩ := h
  have floor := forced_bound (graph m.val) C hC model
  have cap : (circuit (511 - m.val)).size ≤ (forced (graph m.val)).card - 1 + 2 :=
    of_decide_eq_true (fits_all m)
  let k : Fin 512 := ⟨511 - m.val, by omega⟩
  have cert := checked k
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at cert
  refine ⟨circuit k.val, monotone _, earlier_sound _ cert.1.1, ?_, ?_⟩
  · change (circuit (511 - m.val)).size ≤ s + 2
    omega
  · intro u v
    exact (cert.2 u v).trans (flip m u v)

/-- A graph with a single edge needs at most one gate. Its complement needs at least three. -/
theorem sharp :
    (∃ C : Circuit, Monotone2 C ∧ ReadsBack 6 C ∧ C.size ≤ 1 ∧ Represents (graph 1) C) ∧
    ¬ (∃ D : Circuit, Monotone2 D ∧ ReadsBack 6 D ∧ D.size ≤ 2 ∧
        Represents (fun u v => !(graph 1 u v)) D) := by
  constructor
  · have h := checked (⟨1, by decide⟩ : Fin 512)
    change valid 1 = true at h
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨circuit 1, monotone _, earlier_sound _ h.1.1, by decide +kernel, h.2⟩
  · rintro ⟨D, hm, _, hs, hd⟩
    have forced_four : (forced (fun u v => !(graph 1 u v))).card = 4 := by decide +kernel
    have h := forced_bound _ D hm hd
    omega

end PEqualNP.Outside.L_complement_three.Helpers.ComplementThree

theorem PEqualNP.Outside.L_complement_three :
    (∀ (s : ℕ) (G : Fin 3 → Fin 3 → Bool),
      (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧
        PEqualNP.MetaComplexity.NestedCover.ReadsBack 6 C ∧ C.size ≤ s ∧
        PEqualNP.Represents.Represents G C) →
      ∃ D : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 D ∧
        PEqualNP.MetaComplexity.NestedCover.ReadsBack 6 D ∧ D.size ≤ s + 2 ∧
        PEqualNP.Represents.Represents (fun u v => !(G u v)) D) ∧
    (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 6 C ∧ C.size ≤ 1 ∧
      PEqualNP.Represents.Represents (fun u v : Fin 3 => (1 : ℕ).testBit (3 * u.val + v.val)) C) ∧
    ¬ (∃ D : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 D ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 6 D ∧ D.size ≤ 2 ∧
      PEqualNP.Represents.Represents (fun u v : Fin 3 => !((1 : ℕ).testBit (3 * u.val + v.val))) D) := by
  exact ⟨PEqualNP.Outside.L_complement_three.Helpers.ComplementThree.complement,
    PEqualNP.Outside.L_complement_three.Helpers.ComplementThree.sharp⟩
