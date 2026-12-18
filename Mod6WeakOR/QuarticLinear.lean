import Mod6WeakOR.CubicLower
import Mod6WeakOR.CubicShift

open Finset

namespace Mod6Statements

/-! ## Quartic origin degree on at most twenty variables

A degree-`1` ternary separator of a binary quartic is one of `55` block
forms after sorting its linear coefficients. On nine variables each block
meets an odd set of points evenly on every monomial of degree `1` through
`4`, so no binary quartic sums to `1` on that set. Restricting to a
coordinate `9`-face lifts the obstruction to every larger `M`. A degree-`0`
separator is the constant `1`, and a quartic on `M > 4` variables cannot be
nonzero at every nonzero point.

Together these say that every binary quartic on `M ≤ 20` variables has
`F₃` origin degree at least `⌊M / 7⌋`. Past `M = 20` that counting stops,
because `⌊M / 7⌋` reaches `3` at `M = 21`.

For the single quartic `e₁ + e₄` a different argument works for every `M`.
Pack the coordinates into `B = ⌊M / 8⌋` disjoint `8`-blocks. The
block-constant cube, with each block either `0⁸` or `1⁸`, lands in the zero
set: its weight is a multiple of `8`, so both `C(·,1)` and `C(·,4)` are
even. The character `(-1)` to the number of active blocks is `1` at the
origin, and its moment on any monomial that meets fewer than `B` blocks is
`(-1)^h (1-1)^{B-h} = 0`. Every polynomial of degree at most `B - 1` is a
combination of such monomials, so the origin degree is at least `⌊M / 8⌋`.
A weak-OR pair with this quartic therefore satisfies `M ≤ 16b + 7`.

The cube sits in this zero set because every multiple of `8` is a root of
`e₁ + e₄`. A general quartic need not vanish there, so the same blocks do
not yet give `⌊M / 8⌋` for every quartic, and they do not by themselves beat
`2^d` at every degree. The argument does not use an `8`-translate product.
-/

def certTable9 (n0 n1 : Nat) : List Nat :=
  match n0, n1 with
  | 0, 0 => [14, 19, 21, 25, 31, 35, 37, 41, 47, 49, 50, 52, 56, 62, 63, 67, 69, 73, 79, 81, 82, 84, 88, 94, 95,
    97, 98, 100, 104, 110, 111, 112, 115, 117, 119, 121, 123, 125, 126, 129, 130, 131, 132, 133,
    134, 136, 137, 138, 140, 144, 146, 148, 152, 160, 162, 164, 168, 192, 194, 196, 200, 241, 255,
    257, 258, 259, 260, 261, 262, 264, 265, 266, 268, 272, 274, 276, 280, 288, 290, 292, 296, 320,
    322, 324, 328, 369, 383, 384, 386, 388, 392, 433, 447, 465, 479, 481, 495, 496, 503, 507, 509,
    510, 511]
  | 0, 1 => [3, 5, 6, 9, 10, 12, 15, 17, 18, 20, 23, 24, 27, 29, 31, 33, 44, 50, 62, 65, 76, 82, 94, 96, 98, 99,
    100, 101, 103, 104, 105, 107, 109, 113, 118, 122, 124, 129, 140, 146, 158, 168, 171, 173, 174,
    185, 186, 188, 190, 192, 195, 197, 199, 200, 201, 208, 209, 217, 218, 220, 223, 224, 225, 230,
    234, 244, 248, 257, 262, 266, 268, 274, 276, 280, 286, 288, 290, 291, 292, 293, 297, 299, 302,
    305, 309, 310, 319, 322, 324, 327, 333, 336, 341, 342, 350, 352, 353, 384, 387, 389, 393, 397,
    398, 400, 401, 405, 409, 416, 417, 448, 449, 481, 493, 499, 510]
  | 0, 2 => [1, 5, 20, 36, 48, 52, 53, 58, 63, 68, 80, 84, 85, 90, 95, 96, 100, 101, 106, 111, 113, 122, 127,
    131, 136, 140, 141, 142, 150, 152, 153, 157, 158, 166, 168, 169, 173, 174, 176, 178, 181, 182,
    183, 185, 187, 196, 200, 202, 205, 207, 209, 210, 215, 225, 226, 231, 241, 248, 253, 258, 259,
    263, 264, 268, 269, 270, 278, 281, 286, 294, 297, 302, 304, 309, 310, 313, 315, 324, 330, 335,
    337, 353, 369, 388, 394, 399, 401, 417, 433, 449, 465, 481, 500, 506, 511]
  | 0, 3 => [9, 18, 27, 36, 45, 54, 63, 68, 77, 86, 95, 96, 105, 114, 123, 132, 141, 150, 159, 160, 169, 178,
    187, 192, 201, 210, 219, 228, 237, 246, 255]
  | 0, 4 => [4, 8, 15, 19, 20, 24, 28, 35, 36, 40, 44, 51, 55, 59, 60, 67, 68, 72, 76, 83, 87, 91, 92, 99, 103,
    107, 108, 112, 119, 123, 127, 129, 130, 133, 134, 137, 138, 149, 150, 153, 154, 157, 158, 165,
    166, 169, 170, 173, 174, 189, 190, 197, 198, 201, 202, 205, 206, 221, 222, 237, 238, 241, 242]
  | 0, 5 => [1, 2, 4, 8, 15, 33, 34, 35, 36, 37, 38, 40, 41, 42, 44, 80, 81, 82, 84, 88, 95, 113, 114, 115, 116,
    117, 118, 120, 121, 122, 124, 144, 145, 146, 148, 152, 159, 177, 178, 179, 180, 181, 182, 184,
    185, 186, 188, 195, 197, 198, 199, 201, 202, 203, 204, 205, 206, 224, 231, 235, 237, 238, 239]
  | 0, 6 => [2, 28, 30, 32, 38, 42, 46, 50, 54, 58, 60, 66, 68, 72, 76, 80, 84, 88, 94, 96, 98, 124, 126, 129,
    131, 157, 159, 161, 167, 171, 175, 179, 183, 187, 189, 195, 197, 201, 205, 209, 213, 217, 223,
    225, 227, 253, 255]
  | 0, 7 => [7, 11, 13, 14, 15, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 97, 98, 99, 100, 101, 102, 104, 105, 106,
    108, 112, 113, 114, 116, 120, 127, 160, 167, 171, 173, 174, 175, 179, 181, 182, 183, 185, 186,
    187, 188, 189, 190, 192, 199, 203, 205, 206, 207, 211, 213, 214, 215, 217, 218, 219, 220, 221,
    222]
  | 0, 8 => [7, 11, 13, 14, 15, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 97, 98, 99, 100, 101, 102, 104, 105, 106,
    108, 112, 113, 114, 116, 120, 127, 161, 162, 163, 164, 165, 166, 168, 169, 170, 172, 176, 177,
    178, 180, 184, 191, 193, 194, 195, 196, 197, 198, 200, 201, 202, 204, 208, 209, 210, 212, 216,
    223]
  | 0, 9 => [7, 11, 13, 14, 15, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 97, 98, 99, 100, 101, 102, 104, 105, 106,
    108, 112, 113, 114, 116, 120, 127, 161, 162, 163, 164, 165, 166, 168, 169, 170, 172, 176, 177,
    178, 180, 184, 191, 193, 194, 195, 196, 197, 198, 200, 201, 202, 204, 208, 209, 210, 212, 216,
    223]
  | 1, 0 => [1, 6, 7, 12, 13, 14, 15, 20, 21, 36, 37, 52, 53, 62, 63, 66, 67, 68, 69, 72, 73, 74, 75, 80, 81, 96,
    97, 112, 113, 122, 123, 132, 133, 134, 135, 140, 141, 176, 177, 192, 193, 194, 195, 200, 201,
    244, 245, 260, 261, 266, 267, 276, 277, 292, 293, 320, 321, 334, 335, 336, 337, 352, 353, 388,
    389, 442, 443, 448, 449, 510, 511]
  | 1, 1 => [1, 6, 7, 56, 57, 62, 63, 88, 89, 94, 95, 96, 97, 102, 103, 152, 153, 158, 159, 160, 161, 166, 167,
    192, 193, 198, 199, 248, 249, 254, 255]
  | 1, 2 => [1, 12, 13, 20, 21, 24, 25, 36, 37, 40, 41, 48, 49, 60, 61, 66, 67, 78, 79, 86, 87, 90, 91, 102, 103,
    106, 107, 114, 115, 126, 127]
  | 1, 3 => [1, 2, 3, 22, 23, 26, 27, 38, 39, 42, 43, 60, 61, 62, 63, 70, 71, 74, 75, 92, 93, 94, 95, 108, 109,
    110, 111, 116, 117, 120, 121, 132, 133, 134, 135, 136, 137, 138, 139, 144, 145, 158, 159, 160,
    161, 174, 175, 192, 193, 206, 207, 242, 243, 252, 253]
  | 1, 4 => [1, 30, 31, 44, 45, 52, 53, 56, 57, 62, 63, 76, 77, 84, 85, 88, 89, 94, 95, 102, 103, 106, 107, 108,
    109, 114, 115, 116, 117, 120, 121, 134, 135, 138, 139, 140, 141, 146, 147, 148, 149, 152, 153,
    160, 161, 166, 167, 170, 171, 178, 179, 192, 193, 198, 199, 202, 203, 210, 211, 224, 225, 254,
    255]
  | 1, 5 => [1, 14, 15, 16, 17, 30, 31, 32, 33, 46, 47, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 66, 67,
    68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 80, 81, 94, 95, 96, 97, 110, 111, 112, 113, 126, 127]
  | 1, 6 => [1, 14, 15, 16, 17, 30, 31, 32, 33, 46, 47, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 130, 131,
    132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 144, 145, 158, 159, 160, 161, 174, 175, 176,
    177, 190, 191]
  | 1, 7 => [1, 14, 15, 16, 17, 30, 31, 32, 33, 46, 47, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 258, 259,
    260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 272, 273, 286, 287, 288, 289, 302, 303, 304,
    305, 318, 319]
  | 1, 8 => [1, 30, 31, 46, 47, 54, 55, 58, 59, 60, 61, 78, 79, 86, 87, 90, 91, 92, 93, 102, 103, 106, 107, 108,
    109, 114, 115, 116, 117, 120, 121, 134, 135, 138, 139, 140, 141, 146, 147, 148, 149, 152, 153,
    162, 163, 164, 165, 168, 169, 176, 177, 194, 195, 196, 197, 200, 201, 208, 209, 224, 225, 254,
    255]
  | 2, 0 => [1, 2, 3, 28, 29, 30, 31, 44, 45, 46, 47, 48, 49, 50, 51, 76, 77, 78, 79, 80, 81, 82, 83, 96, 97, 98,
    99, 124, 125, 126, 127]
  | 2, 1 => [1, 2, 3, 12, 13, 14, 15, 20, 21, 22, 23, 24, 25, 26, 27, 36, 37, 38, 39, 40, 41, 42, 43, 48, 49, 50,
    51, 60, 61, 62, 63]
  | 2, 2 => [1, 2, 3, 20, 21, 22, 23, 36, 37, 38, 39, 48, 49, 50, 51, 68, 69, 70, 71, 80, 81, 82, 83, 96, 97, 98,
    99, 116, 117, 118, 119]
  | 2, 3 => [1, 2, 3, 28, 29, 30, 31, 44, 45, 46, 47, 48, 49, 50, 51, 76, 77, 78, 79, 80, 81, 82, 83, 96, 97, 98,
    99, 124, 125, 126, 127]
  | 2, 4 => [1, 2, 3, 28, 29, 30, 31, 76, 77, 78, 79, 80, 81, 82, 83, 140, 141, 142, 143, 144, 145, 146, 147,
    192, 193, 194, 195, 220, 221, 222, 223]
  | 2, 5 => [1, 2, 3, 28, 29, 30, 31, 140, 141, 142, 143, 144, 145, 146, 147, 268, 269, 270, 271, 272, 273, 274,
    275, 384, 385, 386, 387, 412, 413, 414, 415]
  | 2, 6 => [1, 2, 3, 4, 5, 6, 7, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 76, 77, 78, 79, 84, 85, 86, 87,
    92, 93, 94, 95, 100, 101, 102, 103, 108, 109, 110, 111, 116, 117, 118, 119, 120, 121, 122, 123]
  | 2, 7 => [1, 2, 3, 4, 5, 6, 7, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 76, 77, 78, 79, 84, 85, 86, 87,
    92, 93, 94, 95, 100, 101, 102, 103, 108, 109, 110, 111, 116, 117, 118, 119, 120, 121, 122, 123]
  | 3, 0 => [1, 2, 3, 4, 5, 6, 7, 24, 25, 26, 27, 28, 29, 30, 31, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51,
    52, 53, 54, 55]
  | 3, 1 => [1, 2, 3, 4, 5, 6, 7, 24, 25, 26, 27, 28, 29, 30, 31, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51,
    52, 53, 54, 55]
  | 3, 2 => [1, 2, 3, 4, 5, 6, 7, 16, 17, 18, 19, 20, 21, 22, 23, 40, 41, 42, 43, 44, 45, 46, 47, 56, 57, 58, 59,
    60, 61, 62, 63]
  | 3, 3 => [1, 2, 3, 4, 5, 6, 7, 16, 17, 18, 19, 20, 21, 22, 23, 72, 73, 74, 75, 76, 77, 78, 79, 88, 89, 90, 91,
    92, 93, 94, 95]
  | 3, 4 => [1, 2, 3, 4, 5, 6, 7, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 120, 121, 122,
    123, 124, 125, 126, 127]
  | 3, 5 => [1, 2, 3, 4, 5, 6, 7, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 120, 121, 122,
    123, 124, 125, 126, 127]
  | 3, 6 => [1, 2, 3, 4, 5, 6, 7, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 120, 121, 122,
    123, 124, 125, 126, 127]
  | 4, 0 => [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59,
    60, 61, 62, 63]
  | 4, 1 => [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27,
    28, 29, 30, 31]
  | 4, 2 => [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27,
    28, 29, 30, 31]
  | 4, 3 => [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27,
    28, 29, 30, 31]
  | 4, 4 => [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27,
    28, 29, 30, 31]
  | 4, 5 => [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27,
    28, 29, 30, 31]
  | 5, 0 => [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27,
    28, 29, 30, 31]
  | 5, 1 => [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27,
    28, 29, 30, 31]
  | 5, 2 => [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27,
    28, 29, 30, 31]
  | 5, 3 => [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27,
    28, 29, 30, 31]
  | 5, 4 => [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27,
    28, 29, 30, 31]
  | 6, 0 => [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27,
    28, 29, 30, 31]
  | 6, 1 => [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27,
    28, 29, 30, 31]
  | 6, 2 => [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27,
    28, 29, 30, 31]
  | 6, 3 => [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27,
    28, 29, 30, 31]
  | 7, 0 => [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27,
    28, 29, 30, 31]
  | 7, 1 => [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27,
    28, 29, 30, 31]
  | 7, 2 => [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27,
    28, 29, 30, 31]
  | 8, 0 => [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27,
    28, 29, 30, 31]
  | 8, 1 => [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27,
    28, 29, 30, 31]
  | 9, 0 => [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27,
    28, 29, 30, 31]
  | _, _ => []


def maskSet9 (m : ℕ) : Finset (Fin 9) :=
  univ.filter (fun i => m.testBit i.val)

def certPts9 (n0 n1 : ℕ) : List (Finset (Fin 9)) :=
  (certTable9 n0 n1).map maskSet9

def blockVal9 (n0 n1 : ℕ) (t : Finset (Fin 9)) : ZMod 3 :=
  1 + (t.filter (fun i => n0 ≤ i.val ∧ i.val < n0 + n1)).card +
    2 * (t.filter (fun i => n0 + n1 ≤ i.val)).card

lemma blockVal9_eq (n0 n1 : ℕ) (t : Finset (Fin 9)) :
    blockVal9 n0 n1 t = 1 + ∑ i ∈ t, blockCoeff8 n0 n1 i.val := by
  classical
  let low := t.filter (fun i => i.val < n0)
  let mid := t.filter (fun i => n0 ≤ i.val ∧ i.val < n0 + n1)
  let high := t.filter (fun i => n0 + n1 ≤ i.val)
  have hlow : ∑ i ∈ low, blockCoeff8 n0 n1 i.val = 0 := by
    apply sum_eq_zero
    intro i hi
    simp [blockCoeff8, (mem_filter.mp hi).2]
  have hmid : ∑ i ∈ mid, blockCoeff8 n0 n1 i.val = (mid.card : ZMod 3) := by
    have hconst : ∀ i ∈ mid, blockCoeff8 n0 n1 i.val = 1 := by
      intro i hi
      rcases (mem_filter.mp hi).2 with ⟨hge, hlt⟩
      simp [blockCoeff8, hge, hlt]
    rw [sum_congr rfl hconst, sum_const, nsmul_one]
  have hhigh : ∑ i ∈ high, blockCoeff8 n0 n1 i.val = (2 * high.card : ZMod 3) := by
    have hconst : ∀ i ∈ high, blockCoeff8 n0 n1 i.val = 2 := by
      intro i hi
      have hge : n0 + n1 ≤ i.val := (mem_filter.mp hi).2
      simp [blockCoeff8, show ¬ i.val < n0 by omega, show ¬ i.val < n0 + n1 by omega]
    rw [sum_congr rfl hconst, sum_const, nsmul_eq_mul, mul_comm]
  have hdisjLM : Disjoint low mid := by
    rw [disjoint_left]
    intro i hi hm
    have hlt : i.val < n0 := (mem_filter.mp hi).2
    have hge : n0 ≤ i.val := ((mem_filter.mp hm).2).1
    omega
  have hdisjH : Disjoint (low ∪ mid) high := by
    rw [disjoint_left]
    intro i hi hh
    have hge : n0 + n1 ≤ i.val := (mem_filter.mp hh).2
    simp only [mem_union] at hi
    rcases hi with hi | hi
    · have hlt : i.val < n0 := (mem_filter.mp hi).2
      omega
    · have hlt : i.val < n0 + n1 := ((mem_filter.mp hi).2).2
      omega
  have hunion : low ∪ mid ∪ high = t := by
    ext i
    constructor
    · intro hi
      simp only [mem_union, low, mid, high, mem_filter] at hi
      rcases hi with (⟨hit, _⟩ | ⟨hit, _⟩) | ⟨hit, _⟩
      · exact hit
      · exact hit
      · exact hit
    · intro hi
      by_cases h1 : i.val < n0
      · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_filter.mpr ⟨hi, h1⟩))))
      · by_cases h2 : i.val < n0 + n1
        · have hge : n0 ≤ i.val := by omega
          exact mem_union.mpr (Or.inl (mem_union.mpr
            (Or.inr (mem_filter.mpr ⟨hi, ⟨hge, h2⟩⟩))))
        · have hge : n0 + n1 ≤ i.val := by omega
          exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hi, hge⟩))
  have hsumt : ∑ i ∈ t, blockCoeff8 n0 n1 i.val =
      (∑ i ∈ low, blockCoeff8 n0 n1 i.val) + (∑ i ∈ mid, blockCoeff8 n0 n1 i.val) +
        ∑ i ∈ high, blockCoeff8 n0 n1 i.val := by
    rw [← hunion, sum_union hdisjH, sum_union hdisjLM, add_assoc]
  simp [blockVal9, hsumt, hlow, hmid, hhigh, zero_add, add_assoc, mid, high]

/-- Pack the membership bits of a 9-set. Bit `i` is set exactly when `i ∈ s`. -/
def packBelow (s : Finset (Fin 9)) : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
    packBelow s n +
      if h : n < 9 then
        if (⟨n, h⟩ : Fin 9) ∈ s then 2 ^ n else 0
      else 0

def natMask (s : Finset (Fin 9)) : ℕ :=
  packBelow s 9

def bitCard (m : ℕ) : ℕ :=
  (List.finRange 9).countP (fun i => m.testBit i.val)

def bitsCover (t s : ℕ) : Bool :=
  (List.finRange 9).all (fun i => !s.testBit i.val || t.testBit i.val)

def maskCount (pts : List ℕ) (m : ℕ) : ℕ :=
  pts.countP (fun t => bitsCover t m)

/-- Every mask below `512` whose popcount lies in `1 .. 4` meets `pts` evenly. -/
def evenOnDegree (pts : List ℕ) : Bool :=
  (List.range 512).all fun m =>
    let c := bitCard m
    (c.ble 0 || !c.ble 4) || maskCount pts m % 2 == 0

def certOkBool9 (n0 n1 : ℕ) : Bool :=
  let raw := certTable9 n0 n1
  (raw.length % 2 == 1) &&
    raw.all (fun t =>
      decide (maskSet9 t ≠ ∅) && decide (blockVal9 n0 n1 (maskSet9 t) ≠ 0)) &&
    evenOnDegree raw

lemma packBelow_lt (s : Finset (Fin 9)) : ∀ n, packBelow s n < 2 ^ n
  | 0 => by simp [packBelow]
  | n + 1 => by
    rw [packBelow]
    have ih := packBelow_lt s n
    have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by
      simpa [Nat.two_pow_succ, Nat.mul_two, Nat.add_comm] using rfl
    by_cases hn : n < 9
    · by_cases hs : (⟨n, hn⟩ : Fin 9) ∈ s
      · have hlt : packBelow s n + 2 ^ n < 2 ^ n + 2 ^ n := Nat.add_lt_add_right ih _
        simpa [hn, hs, hpow] using hlt
      · have hlt : packBelow s n < 2 ^ n + 2 ^ n :=
          Nat.lt_add_right _ ih
        simpa [hn, hs, hpow] using hlt
    · have hlt : packBelow s n < 2 ^ n + 2 ^ n := Nat.lt_add_right _ ih
      simpa [hn, hpow] using hlt

lemma testBit_packBelow (s : Finset (Fin 9)) (n i : ℕ) :
    (packBelow s n).testBit i =
      if hi : i < n then
        if hn : i < 9 then decide ((⟨i, hn⟩ : Fin 9) ∈ s) else false
      else false := by
  induction n generalizing i with
  | zero =>
    simp [packBelow]
  | succ n ih =>
    rw [packBelow]
    by_cases hn : n < 9
    · by_cases hs : (⟨n, hn⟩ : Fin 9) ∈ s
      · rw [dif_pos hn, if_pos hs]
        have hrest : packBelow s n < 2 ^ n := packBelow_lt s n
        have hbit := Nat.testBit_two_pow_mul_add (a := 1) (b := packBelow s n) (i := n)
          hrest i
        rw [show 2 ^ n * 1 + packBelow s n = packBelow s n + 2 ^ n by ring] at hbit
        rw [hbit]
        by_cases hi : i < n
        · rw [if_pos hi, ih, dif_pos hi, dif_pos (Nat.lt_succ_of_lt hi)]
        · rw [if_neg hi]
          by_cases his : i < n + 1
          · have heq : n = i := by omega
            subst heq
            rw [dif_pos (show n < n + 1 by omega), dif_pos hn]
            rw [show (1 : ℕ) = 2 ^ 0 by simp, Nat.testBit_two_pow, Nat.sub_self]
            simp [hs]
          · rw [dif_neg his]
            rw [show (1 : ℕ) = 2 ^ 0 by simp, Nat.testBit_two_pow]
            have hne : 0 ≠ i - n := by omega
            simp [hne]
      · rw [dif_pos hn, if_neg hs, add_zero, ih]
        by_cases hi : i < n
        · rw [dif_pos hi, dif_pos (Nat.lt_succ_of_lt hi)]
        · rw [dif_neg hi]
          by_cases his : i < n + 1
          · have heq : i = n := by omega
            subst heq
            simp [hn, hs, dif_pos]
          · rw [dif_neg his]
    · rw [dif_neg hn, add_zero, ih]
      by_cases hi : i < n
      · rw [dif_pos hi, dif_pos (Nat.lt_succ_of_lt hi)]
      · rw [dif_neg hi]
        by_cases his : i < n + 1
        · have heq : i = n := by omega
          subst heq
          simp [hn, dif_pos]
        · rw [dif_neg his]

lemma testBit_natMask (s : Finset (Fin 9)) (i : Fin 9) :
    (natMask s).testBit i.val = decide (i ∈ s) := by
  rw [natMask, testBit_packBelow, dif_pos i.isLt, dif_pos i.isLt]

lemma bitCard_natMask (s : Finset (Fin 9)) : bitCard (natMask s) = s.card := by
  classical
  unfold bitCard
  have hcount : (List.finRange 9).countP (fun i => (natMask s).testBit i.val) =
      (List.finRange 9).countP (fun i => decide (i ∈ s)) := by
    refine List.countP_congr ?_
    intro i _
    simp [testBit_natMask]
  rw [hcount, List.countP_eq_length_filter]
  have hperm : List.Perm ((List.finRange 9).filter (fun i => decide (i ∈ s))) s.toList := by
    rw [List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) (Finset.nodup_toList s)]
    intro i
    simp [List.mem_filter, List.mem_finRange, Finset.mem_toList]
  rw [hperm.length_eq, Finset.length_toList]

lemma bitsCover_iff (t : ℕ) (s : Finset (Fin 9)) :
    bitsCover t (natMask s) = true ↔ s ⊆ maskSet9 t := by
  rw [bitsCover, List.all_eq_true]
  constructor
  · intro h i hi
    have hbit := h i (List.mem_finRange i)
    simp only [Bool.or_eq_true, Bool.not_eq_true] at hbit
    rw [testBit_natMask] at hbit
    have ht : t.testBit i.val = true := by
      simpa [hi] using hbit
    simp [maskSet9, ht]
  · intro hsub i hi
    rw [testBit_natMask]
    by_cases hs : (i ∈ s)
    · have ht : i ∈ maskSet9 t := hsub hs
      simp [maskSet9] at ht
      simp [hs, ht]
    · simp [hs]

lemma containCount_mask9 (pts : List ℕ) (s : Finset (Fin 9)) :
    containCount (pts.map maskSet9) s = maskCount pts (natMask s) := by
  induction pts with
  | nil => simp [containCount, maskCount]
  | cons t pts ih =>
    rw [List.map_cons, containCount_cons, maskCount, List.countP_cons, ← maskCount, ih]
    by_cases hsub : s ⊆ maskSet9 t
    · simp [maskCount, hsub, (bitsCover_iff t s).mpr hsub]
    · have hnot : bitsCover t (natMask s) = false := by
        cases hbit : bitsCover t (natMask s)
        · rfl
        · exact absurd ((bitsCover_iff t s).mp hbit) hsub
      simp [maskCount, hsub, hnot]

lemma even_of_evenOnDegree (pts : List ℕ) (h : evenOnDegree pts = true)
    (s : Finset (Fin 9)) (h1 : 1 ≤ s.card) (h4 : s.card ≤ 4) :
    Even (containCount (pts.map maskSet9) s) := by
  rw [containCount_mask9]
  have hm : natMask s < 512 := by
    simpa [natMask] using packBelow_lt s 9
  have hrow := (List.all_eq_true.mp h) (natMask s) (List.mem_range.mpr hm)
  have hc : bitCard (natMask s) = s.card := bitCard_natMask s
  have hskip : (s.card.ble 0 || !s.card.ble 4) = false := by
    have hble0 : s.card.ble 0 = false := by
      cases hble : s.card.ble 0
      · rfl
      · exact absurd (Nat.le_of_ble_eq_true hble) (by omega : ¬ s.card ≤ 0)
    have hble4 : s.card.ble 4 = true := Nat.ble_eq_true_of_le h4
    simp [hble0, hble4]
  rw [hc] at hrow
  simp [hskip] at hrow
  exact Nat.even_iff.mpr hrow

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
theorem certOk9_0_0 : certOkBool9 0 0 = true := by
  decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
theorem certOk9_0_1 : certOkBool9 0 1 = true := by
  decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
theorem certOk9_0_2 : certOkBool9 0 2 = true := by
  decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
theorem certOk9_0_3 : certOkBool9 0 3 = true := by
  decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
theorem certOk9_0_4 : certOkBool9 0 4 = true := by
  decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
theorem certOk9_0_5 : certOkBool9 0 5 = true := by
  decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
theorem certOk9_0_6 : certOkBool9 0 6 = true := by
  decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
theorem certOk9_0_7 : certOkBool9 0 7 = true := by
  decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
theorem certOk9_0_8 : certOkBool9 0 8 = true := by
  decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
theorem certOk9_0_9 : certOkBool9 0 9 = true := by
  decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
theorem certOk9_1_0 : certOkBool9 1 0 = true := by
  decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
theorem certOk9_1_1 : certOkBool9 1 1 = true := by
  decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
theorem certOk9_1_2 : certOkBool9 1 2 = true := by
  decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
theorem certOk9_1_3 : certOkBool9 1 3 = true := by
  decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
theorem certOk9_1_4 : certOkBool9 1 4 = true := by
  decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
theorem certOk9_1_5 : certOkBool9 1 5 = true := by
  decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
theorem certOk9_1_6 : certOkBool9 1 6 = true := by
  decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
theorem certOk9_1_7 : certOkBool9 1 7 = true := by
  decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
theorem certOk9_1_8 : certOkBool9 1 8 = true := by
  decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
theorem certOk9_2_0 : certOkBool9 2 0 = true := by
  decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
theorem certOk9_2_1 : certOkBool9 2 1 = true := by
  decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
theorem certOk9_2_2 : certOkBool9 2 2 = true := by
  decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
theorem certOk9_2_3 : certOkBool9 2 3 = true := by
  decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
theorem certOk9_2_4 : certOkBool9 2 4 = true := by
  decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
theorem certOk9_2_5 : certOkBool9 2 5 = true := by
  decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
theorem certOk9_2_6 : certOkBool9 2 6 = true := by
  decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
theorem certOk9_2_7 : certOkBool9 2 7 = true := by
  decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
theorem certOk9_3_0 : certOkBool9 3 0 = true := by
  decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
theorem certOk9_3_1 : certOkBool9 3 1 = true := by
  decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
theorem certOk9_3_2 : certOkBool9 3 2 = true := by
  decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
theorem certOk9_3_3 : certOkBool9 3 3 = true := by
  decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
theorem certOk9_3_4 : certOkBool9 3 4 = true := by
  decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
theorem certOk9_3_5 : certOkBool9 3 5 = true := by
  decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
theorem certOk9_3_6 : certOkBool9 3 6 = true := by
  decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
theorem certOk9_4_0 : certOkBool9 4 0 = true := by
  decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
theorem certOk9_4_1 : certOkBool9 4 1 = true := by
  decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
theorem certOk9_4_2 : certOkBool9 4 2 = true := by
  decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
theorem certOk9_4_3 : certOkBool9 4 3 = true := by
  decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
theorem certOk9_4_4 : certOkBool9 4 4 = true := by
  decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
theorem certOk9_4_5 : certOkBool9 4 5 = true := by
  decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
theorem certOk9_5_0 : certOkBool9 5 0 = true := by
  decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
theorem certOk9_5_1 : certOkBool9 5 1 = true := by
  decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
theorem certOk9_5_2 : certOkBool9 5 2 = true := by
  decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
theorem certOk9_5_3 : certOkBool9 5 3 = true := by
  decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
theorem certOk9_5_4 : certOkBool9 5 4 = true := by
  decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
theorem certOk9_6_0 : certOkBool9 6 0 = true := by
  decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
theorem certOk9_6_1 : certOkBool9 6 1 = true := by
  decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
theorem certOk9_6_2 : certOkBool9 6 2 = true := by
  decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
theorem certOk9_6_3 : certOkBool9 6 3 = true := by
  decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
theorem certOk9_7_0 : certOkBool9 7 0 = true := by
  decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
theorem certOk9_7_1 : certOkBool9 7 1 = true := by
  decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
theorem certOk9_7_2 : certOkBool9 7 2 = true := by
  decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
theorem certOk9_8_0 : certOkBool9 8 0 = true := by
  decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
theorem certOk9_8_1 : certOkBool9 8 1 = true := by
  decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
theorem certOk9_9_0 : certOkBool9 9 0 = true := by
  decide

lemma certOk_of_all9 (n0 n1 : ℕ) (h0 : n0 < 10) (hsum : n0 + n1 ≤ 9) :
    certOkBool9 n0 n1 = true := by
  match n0 with
  | 0 =>
    match n1 with
    | 0 => exact certOk9_0_0
    | 1 => exact certOk9_0_1
    | 2 => exact certOk9_0_2
    | 3 => exact certOk9_0_3
    | 4 => exact certOk9_0_4
    | 5 => exact certOk9_0_5
    | 6 => exact certOk9_0_6
    | 7 => exact certOk9_0_7
    | 8 => exact certOk9_0_8
    | 9 => exact certOk9_0_9
    | _ + 10 => omega
  | 1 =>
    match n1 with
    | 0 => exact certOk9_1_0
    | 1 => exact certOk9_1_1
    | 2 => exact certOk9_1_2
    | 3 => exact certOk9_1_3
    | 4 => exact certOk9_1_4
    | 5 => exact certOk9_1_5
    | 6 => exact certOk9_1_6
    | 7 => exact certOk9_1_7
    | 8 => exact certOk9_1_8
    | _ + 9 => omega
  | 2 =>
    match n1 with
    | 0 => exact certOk9_2_0
    | 1 => exact certOk9_2_1
    | 2 => exact certOk9_2_2
    | 3 => exact certOk9_2_3
    | 4 => exact certOk9_2_4
    | 5 => exact certOk9_2_5
    | 6 => exact certOk9_2_6
    | 7 => exact certOk9_2_7
    | _ + 8 => omega
  | 3 =>
    match n1 with
    | 0 => exact certOk9_3_0
    | 1 => exact certOk9_3_1
    | 2 => exact certOk9_3_2
    | 3 => exact certOk9_3_3
    | 4 => exact certOk9_3_4
    | 5 => exact certOk9_3_5
    | 6 => exact certOk9_3_6
    | _ + 7 => omega
  | 4 =>
    match n1 with
    | 0 => exact certOk9_4_0
    | 1 => exact certOk9_4_1
    | 2 => exact certOk9_4_2
    | 3 => exact certOk9_4_3
    | 4 => exact certOk9_4_4
    | 5 => exact certOk9_4_5
    | _ + 6 => omega
  | 5 =>
    match n1 with
    | 0 => exact certOk9_5_0
    | 1 => exact certOk9_5_1
    | 2 => exact certOk9_5_2
    | 3 => exact certOk9_5_3
    | 4 => exact certOk9_5_4
    | _ + 5 => omega
  | 6 =>
    match n1 with
    | 0 => exact certOk9_6_0
    | 1 => exact certOk9_6_1
    | 2 => exact certOk9_6_2
    | 3 => exact certOk9_6_3
    | _ + 4 => omega
  | 7 =>
    match n1 with
    | 0 => exact certOk9_7_0
    | 1 => exact certOk9_7_1
    | 2 => exact certOk9_7_2
    | _ + 3 => omega
  | 8 =>
    match n1 with
    | 0 => exact certOk9_8_0
    | 1 => exact certOk9_8_1
    | _ + 2 => omega
  | 9 =>
    match n1 with
    | 0 => exact certOk9_9_0
    | _ + 1 => omega
  | _ + 10 => omega

lemma cert_odd9 (n0 n1 : ℕ) (h : certOkBool9 n0 n1 = true) : Odd (certPts9 n0 n1).length := by
  obtain ⟨hab, _⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨ha, _⟩ := Bool.and_eq_true_iff.mp hab
  rw [certPts9, List.length_map]
  exact Nat.odd_iff.mpr (beq_iff_eq.mp ha)

lemma cert_point9 (n0 n1 : ℕ) (h : certOkBool9 n0 n1 = true) {t : Finset (Fin 9)}
    (ht : t ∈ certPts9 n0 n1) : t ≠ ∅ ∧ blockVal9 n0 n1 t ≠ 0 := by
  obtain ⟨hab, _⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨_, hb⟩ := Bool.and_eq_true_iff.mp hab
  rw [certPts9, List.mem_map] at ht
  obtain ⟨m, hm, rfl⟩ := ht
  have hpt := (List.all_eq_true.mp hb) m hm
  obtain ⟨he, hv⟩ := Bool.and_eq_true_iff.mp hpt
  exact ⟨of_decide_eq_true he, of_decide_eq_true hv⟩

lemma cert_even9 (n0 n1 : ℕ) (h : certOkBool9 n0 n1 = true) (s : Finset (Fin 9))
    (h1 : 1 ≤ s.card) (h3 : s.card ≤ 4) : Even (containCount (certPts9 n0 n1) s) := by
  obtain ⟨_, hc⟩ := Bool.and_eq_true_iff.mp h
  simpa [certPts9] using even_of_evenOnDegree (certTable9 n0 n1) hc s h1 h3

def bucket9 (c : Fin 9 → ZMod 3) (v : ZMod 3) : List (Fin 9) :=
  (univ.filter (fun i => c i = v)).sort

def sortedCoords9 (c : Fin 9 → ZMod 3) : List (Fin 9) :=
  bucket9 c 0 ++ (bucket9 c 1 ++ bucket9 c 2)

lemma bucket_card_sum9 (c : Fin 9 → ZMod 3) :
    (univ.filter (fun i : Fin 9 => c i = 0)).card +
      ((univ.filter (fun i => c i = 1)).card +
        (univ.filter (fun i => c i = 2)).card) = 9 := by
  classical
  have h := card_eq_sum_card_fiberwise
    (s := (univ : Finset (Fin 9))) (t := (univ : Finset (ZMod 3))) (f := c)
    (fun _ _ => mem_univ _)
  have huniv : (univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
  rw [huniv, card_univ, Fintype.card_fin] at h
  have h0 : (0 : ZMod 3) ∉ ({1, 2} : Finset (ZMod 3)) := by decide
  have h1 : (1 : ZMod 3) ∉ ({2} : Finset (ZMod 3)) := by decide
  rw [Finset.sum_insert h0, Finset.sum_insert h1, Finset.sum_singleton] at h
  exact h.symm

lemma sorted_length9 (c : Fin 9 → ZMod 3) : (sortedCoords9 c).length = 9 := by
  unfold sortedCoords9
  rw [List.length_append, List.length_append]
  simp only [bucket9, length_sort]
  exact bucket_card_sum9 c

lemma bucket_nodup9 (c : Fin 9 → ZMod 3) (v : ZMod 3) : (bucket9 c v).Nodup := by
  simpa [bucket9] using Finset.sort_nodup _

lemma bucket_mem9 (c : Fin 9 → ZMod 3) {v : ZMod 3} {i : Fin 9} :
    i ∈ bucket9 c v ↔ c i = v := by
  simp [bucket9, mem_sort]

lemma bucket_disjoint9 (c : Fin 9 → ZMod 3) {v w : ZMod 3} (hvw : v ≠ w) :
    List.Disjoint (bucket9 c v) (bucket9 c w) := by
  rw [List.disjoint_iff_ne]
  intro a ha b hb hab
  subst hab
  exact hvw (((bucket_mem9 c).mp ha).symm.trans ((bucket_mem9 c).mp hb))

lemma sorted_nodup9 (c : Fin 9 → ZMod 3) : (sortedCoords9 c).Nodup := by
  refine List.Nodup.append (bucket_nodup9 c 0)
    (List.Nodup.append (bucket_nodup9 c 1) (bucket_nodup9 c 2)
      (bucket_disjoint9 c (by decide : (1 : ZMod 3) ≠ 2))) ?_
  rw [List.disjoint_iff_ne]
  intro a ha b hb hab
  subst hab
  simp only [List.mem_append] at hb
  rcases hb with hb | hb
  · exact (List.disjoint_iff_ne.mp (bucket_disjoint9 c (by decide : (0 : ZMod 3) ≠ 1)))
      a ha a hb rfl
  · exact (List.disjoint_iff_ne.mp (bucket_disjoint9 c (by decide : (0 : ZMod 3) ≠ 2)))
      a ha a hb rfl

def sortFn9 (c : Fin 9 → ZMod 3) (i : Fin 9) : Fin 9 :=
  (sortedCoords9 c).get (Fin.cast (sorted_length9 c).symm i)

lemma sortFn9_injective (c : Fin 9 → ZMod 3) : Function.Injective (sortFn9 c) := by
  intro i j hij
  apply Fin.ext
  have hidx := (List.Nodup.get_inj_iff (sorted_nodup9 c)).mp hij
  simpa using congrArg Fin.val hidx

lemma sortFn9_bijective (c : Fin 9 → ZMod 3) : Function.Bijective (sortFn9 c) :=
  Finite.injective_iff_bijective.mp (sortFn9_injective c)

noncomputable def sortEquiv9 (c : Fin 9 → ZMod 3) : Fin 9 ≃ Fin 9 :=
  Equiv.ofBijective (sortFn9 c) (sortFn9_bijective c)

lemma sortFn9_coeff (c : Fin 9 → ZMod 3) (i : Fin 9) :
    c (sortFn9 c i) =
      blockCoeff8 (bucket9 c 0).length (bucket9 c 1).length i.val := by
  let n0 := (bucket9 c 0).length
  let n1 := (bucket9 c 1).length
  let rest := bucket9 c 1 ++ bucket9 c 2
  have hidx : i.val < (bucket9 c 0 ++ rest).length := by
    simpa [sortedCoords9, rest] using
      (show i.val < (sortedCoords9 c).length from by rw [sorted_length9 c]; exact i.isLt)
  have hget : sortFn9 c i = (bucket9 c 0 ++ rest)[i.val]'hidx := by
    unfold sortFn9
    rw [List.get_eq_getElem]
    dsimp [sortedCoords9, rest]
    rfl
  by_cases hlt : i.val < n0
  · have happ := List.getElem_append_left (as := bucket9 c 0) (bs := rest) (i := i.val) hlt
      (h' := hidx)
    have hmem := List.get_mem (bucket9 c 0) ⟨i.val, hlt⟩
    have hc0 : c ((bucket9 c 0)[i.val]) = 0 := (bucket_mem9 c).mp hmem
    have hb : blockCoeff8 (bucket9 c 0).length (bucket9 c 1).length i.val = 0 := by
      simp [blockCoeff8, hlt, n0]
    rw [hget, happ, hc0, hb]
  · by_cases hmid : i.val < n0 + n1
    · have hi2 : i.val - n0 < n1 := by omega
      have h1 := List.getElem_append_right (as := bucket9 c 0) (bs := rest)
        (i := i.val) (by simpa [n0] using hlt) (h₂ := hidx)
      have h2len : i.val - n0 < (bucket9 c 1 ++ bucket9 c 2).length := by
        simpa [List.length_append] using Nat.lt_add_right (bucket9 c 2).length hi2
      have h2 := List.getElem_append_left (as := bucket9 c 1) (bs := bucket9 c 2)
        (i := i.val - n0) hi2 (h' := h2len)
      have hmem := List.get_mem (bucket9 c 1) ⟨i.val - n0, hi2⟩
      have hc1 : c ((bucket9 c 1)[i.val - n0]) = 1 := (bucket_mem9 c).mp hmem
      have hb : blockCoeff8 (bucket9 c 0).length (bucket9 c 1).length i.val = 1 := by
        simp [blockCoeff8, hlt, hmid, n0, n1]
      rw [hget, h1, h2, hc1, hb]
    · have h8 : n0 + (n1 + (bucket9 c 2).length) = 9 := by
        simpa [n0, n1, bucket9, length_sort] using bucket_card_sum9 c
      have hi3 : i.val - (n0 + n1) < (bucket9 c 2).length := by
        have hi8 : i.val < 9 := i.isLt
        omega
      have hge : (bucket9 c 1).length ≤ i.val - n0 := by
        have h0 : n0 ≤ i.val := by omega
        have hsum : n0 + n1 ≤ i.val := by omega
        simp only [n1] at hsum ⊢
        omega
      have h2len : i.val - n0 < (bucket9 c 1 ++ bucket9 c 2).length := by
        have hsum : (bucket9 c 1 ++ bucket9 c 2).length = n1 + (bucket9 c 2).length := by
          simp [List.length_append, n1, bucket9, length_sort]
        have hi8 : i.val < 9 := i.isLt
        rw [hsum]
        omega
      have h1 := List.getElem_append_right (as := bucket9 c 0) (bs := rest)
        (i := i.val) (by omega) (h₂ := hidx)
      have h2 := List.getElem_append_right (as := bucket9 c 1) (bs := bucket9 c 2)
        (i := i.val - n0) hge (h₂ := h2len)
      have hlast : i.val - n0 - (bucket9 c 1).length < (bucket9 c 2).length := by
        simpa [n1, Nat.sub_sub] using hi3
      have hmem := List.get_mem (bucket9 c 2) ⟨i.val - n0 - (bucket9 c 1).length, hlast⟩
      have hc2 : c ((bucket9 c 2)[i.val - n0 - (bucket9 c 1).length]) = 2 :=
        (bucket_mem9 c).mp hmem
      have hb : blockCoeff8 (bucket9 c 0).length (bucket9 c 1).length i.val = 2 := by
        simp [blockCoeff8, hlt, hmid, n0, n1]
      rw [hget, h1, h2, hc2, hb]

def renamePoly9 (e : Fin 9 ≃ Fin 9) (p : Poly (ZMod 2) (Fin 9) 4) :
    Poly (ZMod 2) (Fin 9) 4 where
  coeff s := p.coeff (s.map e.toEmbedding)
  coeff_eq_zero := by
    intro s hs
    exact p.coeff_eq_zero _ (by simpa [card_map] using hs)

lemma eval_renamePoly9 (e : Fin 9 ≃ Fin 9) (p : Poly (ZMod 2) (Fin 9) 4) (V : Finset (Fin 9)) :
    eval (renamePoly9 e p) V = eval p (V.map e.toEmbedding) := by
  classical
  unfold eval renamePoly9
  refine sum_bij (fun s _ => s.map e.toEmbedding) ?_ ?_ ?_ ?_
  · intro s hs
    exact mem_powerset.mpr (map_subset_map.mpr (mem_powerset.mp hs))
  · intro s _ t _ h
    exact map_injective e.toEmbedding h
  · intro t ht
    refine ⟨t.map e.symm.toEmbedding, ?_, ?_⟩
    · rw [mem_powerset]
      intro i hi
      obtain ⟨j, hj, rfl⟩ := mem_map.mp hi
      obtain ⟨k, hk, rfl⟩ := mem_map.mp ((mem_powerset.mp ht) hj)
      simpa using hk
    · ext i
      simp only [mem_map]
      constructor
      · rintro ⟨j, hj, rfl⟩
        obtain ⟨k, hk, rfl⟩ := hj
        simpa using hk
      · intro hi
        exact ⟨e.symm i, ⟨i, hi, rfl⟩, by simp⟩
  · intro s _
    rfl

lemma linear_on_block9 (P : BoolPoly 9 1) (e : Fin 9 ≃ Fin 9) (n0 n1 : ℕ)
    (h0 : P.coeff ∅ = 1)
    (hc : ∀ i : Fin 9, P.coeff {e i} = blockCoeff8 n0 n1 i.val)
    (V : Finset (Fin 9)) :
    bpEval P (indicator (V.map e.toEmbedding)) = blockVal9 n0 n1 V := by
  rw [bpEval_linear, h0]
  have hsum : ∑ i ∈ V.map e.toEmbedding, P.coeff ({i} : Finset (Fin 9)) =
      ∑ j ∈ V, blockCoeff8 n0 n1 j.val := by
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl ?_
    intro j _
    exact hc j
  rw [hsum, blockVal9_eq, add_comm]

theorem quartic_fin9_not_originLE_one (g : Poly (ZMod 2) (Fin 9) 4) :
    ¬ Embedding.OriginLE (Embedding.zeros g) 1 := by
  intro hle
  obtain ⟨P, hsep⟩ := originSep_of_originLE g hle
  let c : Fin 9 → ZMod 3 := fun i => P.coeff ({i} : Finset (Fin 9))
  let e := sortEquiv9 c
  let n0 := (bucket9 c 0).length
  let n1 := (bucket9 c 1).length
  have hcards := bucket_card_sum9 c
  have hn : n0 + n1 ≤ 9 := by
    have hn2 : n0 + n1 + (bucket9 c 2).length = 9 := by
      simpa [n0, n1, bucket9, length_sort, add_assoc] using hcards
    omega
  have hok := certOk_of_all9 n0 n1 (by omega) hn
  let g' := renamePoly9 e g
  have hconst : P.coeff (∅ : Finset (Fin 9)) = 1 := by
    rw [← bpEval_zero]
    exact hsep.1
  have hval : ∀ t ∈ certPts9 n0 n1, eval g' t = 1 := by
    intro t ht
    have ⟨hne, hb⟩ := cert_point9 n0 n1 hok ht
    by_contra hbad
    rw [eval_renamePoly9] at hbad
    have hzero : eval g (t.map e.toEmbedding) = 0 := (zmod2_ne_one _).mp hbad
    have hx : indicator (t.map e.toEmbedding) ≠ 0 := by
      intro h0
      obtain ⟨i, hi⟩ := (Finset.ne_empty_iff_nonempty).mp hne
      have hmem : e i ∈ t.map e.toEmbedding := mem_map.mpr ⟨i, hi, rfl⟩
      have hone : indicator (t.map e.toEmbedding) (e i) = 1 := by
        unfold indicator
        rw [if_pos hmem]
      rw [h0, Pi.zero_apply] at hone
      exact zero_ne_one hone
    have hbp := hsep.2 (indicator (t.map e.toEmbedding)) hx
      (by simpa [bSupp_indicator] using hzero)
    have hc : ∀ i : Fin 9, P.coeff {e i} = blockCoeff8 n0 n1 i.val := by
      intro i
      have he : e i = sortFn9 c i := by simp [e, sortEquiv9, Equiv.ofBijective_apply]
      simpa [c, he] using sortFn9_coeff c i
    have hlin := linear_on_block9 P e n0 n1 hconst hc t
    rw [hlin] at hbp
    exact hb hbp
  exact no_odd_section g' (certPts9 n0 n1) (cert_odd9 n0 n1 hok) hval
    (fun s h1 h3 => cert_even9 n0 n1 hok s h1 h3)


/-! ### No degree-`1` separator from nine variables up -/

lemma sum_powerset_map {α β R : Type} [AddCommMonoid R] [DecidableEq α] [DecidableEq β]
    (e : α ↪ β) (V : Finset α) (f : Finset β → R) :
    ∑ s ∈ V.powerset, f (s.map e) = ∑ t ∈ (V.map e).powerset, f t := by
  classical
  refine sum_bij (fun s _ => s.map e) ?_ ?_ ?_ ?_
  · intro s hs
    exact mem_powerset.mpr (map_subset_map.mpr (mem_powerset.mp hs))
  · intro s _ t _ h
    exact map_injective e h
  · intro t ht
    refine ⟨t.preimage e (e.injective.injOn), ?_, ?_⟩
    · rw [mem_powerset]
      intro a ha
      rw [mem_preimage] at ha
      obtain ⟨b, hb, he⟩ := mem_map.mp ((mem_powerset.mp ht) ha)
      cases e.injective he
      exact hb
    · ext b
      simp only [mem_map, mem_preimage]
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact ha
      · intro hb
        obtain ⟨a, _, rfl⟩ := mem_map.mp ((mem_powerset.mp ht) hb)
        exact ⟨a, hb, rfl⟩
  · intro s _
    rfl

def facePoly {M : ℕ} (h : 9 ≤ M) (q : Poly (ZMod 2) (Fin M) 4) :
    Poly (ZMod 2) (Fin 9) 4 where
  coeff s := q.coeff (s.map (Fin.castLEEmb h))
  coeff_eq_zero := by
    intro s hs
    exact q.coeff_eq_zero _ (by simpa [card_map] using hs)

lemma eval_facePoly {M : ℕ} (h : 9 ≤ M) (q : Poly (ZMod 2) (Fin M) 4)
    (V : Finset (Fin 9)) :
    eval (facePoly h q) V = eval q (V.map (Fin.castLEEmb h)) := by
  classical
  unfold eval facePoly
  exact sum_powerset_map (Fin.castLEEmb h) V q.coeff

def faceSep {M : ℕ} (h : 9 ≤ M) (P : BoolPoly M 1) : BoolPoly 9 1 where
  coeff s := P.coeff (s.map (Fin.castLEEmb h))
  deg_le := by
    intro s hs
    exact P.deg_le _ (by simpa [card_map] using hs)

lemma bpEval_faceSep {M : ℕ} (h : 9 ≤ M) (P : BoolPoly M 1) (V : Finset (Fin 9)) :
    bpEval (faceSep h P) (indicator V) =
      bpEval P (indicator (V.map (Fin.castLEEmb h))) := by
  classical
  rw [bpEval_indicator, bpEval_indicator]
  exact sum_powerset_map (Fin.castLEEmb h) V P.coeff

lemma indicator_bSupp_self {M : ℕ} (x : Fin M → ZMod 2) :
    indicator (bSupp x) = x := by
  funext i
  simp only [indicator, mem_bSupp]
  by_cases hx : x i = 0
  · simp [hx]
  · have h01 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
    have h1 : x i = 1 := (h01 (x i)).resolve_left hx
    simp [hx, h1]

lemma bSupp_indicator_nonempty {M : ℕ} {x : Fin M → ZMod 2} (hx : x ≠ 0) :
    (bSupp x).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro hempty
  apply hx
  funext i
  by_contra hi
  have : i ∈ bSupp x := mem_bSupp.mpr hi
  simp [hempty] at this

lemma face_originSep {M : ℕ} (h : 9 ≤ M) (q : Poly (ZMod 2) (Fin M) 4)
    (P : BoolPoly M 1) (hsep : OriginSep P q) :
    OriginSep (faceSep h P) (facePoly h q) := by
  refine ⟨?_, ?_⟩
  · rw [bpEval_zero]
    have hempty : ((∅ : Finset (Fin 9)).map (Fin.castLEEmb h)) = ∅ := by simp
    simpa [faceSep, hempty, bpEval_zero] using hsep.1
  intro x hx hq
  have hne := bSupp_indicator_nonempty hx
  let y : Fin M → ZMod 2 := indicator ((bSupp x).map (Fin.castLEEmb h))
  have hy : y ≠ 0 := by
    intro h0
    obtain ⟨i, hi⟩ := hne
    have hmem : Fin.castLEEmb h i ∈ (bSupp x).map (Fin.castLEEmb h) :=
      mem_map.mpr ⟨i, hi, rfl⟩
    have hone : y (Fin.castLEEmb h i) = 1 := by
      unfold y indicator
      rw [if_pos hmem]
    rw [h0, Pi.zero_apply] at hone
    exact zero_ne_one hone
  have hqy : eval q (bSupp y) = 0 := by
    rw [show bSupp y = (bSupp x).map (Fin.castLEEmb h) by simp [y, bSupp_indicator]]
    rw [eval_facePoly] at hq
    simpa using hq
  have hbp := hsep.2 y hy hqy
  rw [← indicator_bSupp_self x, bpEval_faceSep]
  simpa [y, bSupp_indicator] using hbp

theorem quartic_origin_ge_two {M : ℕ} (hM : 9 ≤ M) (q : Poly (ZMod 2) (Fin M) 4) :
    ¬ Embedding.OriginLE (Embedding.zeros q) 1 := by
  intro hle
  obtain ⟨P, hsep⟩ := originSep_of_originLE q hle
  exact quartic_fin9_not_originLE_one (facePoly hM q)
    (originLE_of_originSep (facePoly hM q) (faceSep hM P) (face_originSep hM q P hsep))

/-! ### Degree `0` dies as soon as the cube is larger than the degree -/

lemma bpEval_deg_zero {M : ℕ} (P : BoolPoly M 0) (x : Fin M → ZMod 2) :
    bpEval P x = P.coeff ∅ := by
  classical
  rw [bpEval]
  refine Finset.sum_eq_single (∅ : Finset (Fin M)) ?_ ?_
  · intro s _ hne
    have hpos : 0 < s.card := by
      have hcard : s.card ≠ 0 := by
        intro h0
        exact hne (card_eq_zero.mp h0)
      omega
    exact P.deg_le s hpos
  · intro hempty
    exact (hempty (mem_powerset.mpr (empty_subset _))).elim

theorem quartic_not_originLE_zero {M : ℕ} (hM : 4 < M) (q : Poly (ZMod 2) (Fin M) 4) :
    ¬ Embedding.OriginLE (Embedding.zeros q) 0 := by
  intro hle
  obtain ⟨P, hsep⟩ := originSep_of_originLE q hle
  have hconst : ∀ x, bpEval P x = 1 := by
    intro x
    rw [bpEval_deg_zero, ← bpEval_deg_zero P 0, hsep.1]
  obtain ⟨ε, hε, hq0⟩ := exists_flat_zero q hM (LinearMap.id : (Fin M → ZMod 2) →ₗ[ZMod 2] (Fin M → ZMod 2))
  have hkill := hsep.2 ε hε (by simpa using hq0)
  rw [hconst] at hkill
  exact one_ne_zero hkill

/-! ### The ratio `⌊M / 7⌋` through twenty variables -/

theorem quartic_small_seventh {M : ℕ} (hM : M ≤ 20) (q : Poly (ZMod 2) (Fin M) 4) {k : ℕ}
    (h : Embedding.OriginLE (Embedding.zeros q) k) : M / 7 ≤ k := by
  by_contra hlt
  have hk : k < M / 7 := Nat.lt_of_not_ge hlt
  by_cases h9 : 9 ≤ M
  · have hk1 : k ≤ 1 := by
      have hdiv : M / 7 ≤ 20 / 7 := Nat.div_le_div_right hM
      have h207 : 20 / 7 = 2 := by decide
      omega
    exact quartic_origin_ge_two h9 q (originLE_mono h hk1)
  · have hsmall : M ≤ 8 := by omega
    by_cases h7 : 7 ≤ M
    · have hdiv : M / 7 = 1 := by
        interval_cases M <;> decide
      have hk0 : k = 0 := by omega
      exact quartic_not_originLE_zero (by omega : 4 < M) q (by simpa [hk0] using h)
    · have h0 : M / 7 = 0 := by
        have hle6 : M ≤ 6 := by omega
        interval_cases M <;> decide
      omega

/-- For `M ≤ 20`, a quartic weak-OR pair satisfies `M ≤ 14b + 6`. The factor
`14` is `7 · 2` from the separator `1 - F²` of degree at most `2b`, via
`fraction_ground_le`. Past `M = 20` this says nothing. -/
theorem quartic_weakOR_seventh {M b : ℕ} (hM : M ≤ 20)
    (q : Poly (ZMod 2) (Fin M) 4) (F : Poly (ZMod 3) (Fin M) b)
    (hpair : WeakORPair q F) : M ≤ 14 * b + 6 := by
  have hsep := originSep_of_weakOR q F hpair
  have hle := originLE_of_originSep q (separatorOf F) hsep
  have hdiv : M / 7 ≤ 2 * b := quartic_small_seventh hM q hle
  have hM' := fraction_ground_le (t := 7) (by omega) hdiv
  have hsub : 7 - 1 = 6 := by decide
  rw [hsub] at hM'
  have hcoeff : 7 * (2 * b) + 6 = 14 * b + 6 := by ring
  rwa [hcoeff] at hM'

end Mod6Statements
