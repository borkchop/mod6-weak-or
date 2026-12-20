import Mod6WeakOR.CutM6Cert.Cover5_01
import Mod6WeakOR.CutM6Cert.Cover5_02
import Mod6WeakOR.CutM6Cert.Cover5_03
import Mod6WeakOR.CutM6Cert.Cover5_04
import Mod6WeakOR.CutM6Cert.Cover5_05
import Mod6WeakOR.CutM6Cert.Cover5_06
import Mod6WeakOR.CutM6Cert.Cover5_07
import Mod6WeakOR.CutM6Cert.Cover5_08
import Mod6WeakOR.CutM6Cert.Cover5_09
import Mod6WeakOR.CutM6Cert.Cover5_10
import Mod6WeakOR.CutM6Cert.Cover5_11
import Mod6WeakOR.CutM6Cert.Cover5_12
import Mod6WeakOR.CutM6Cert.Cover5_13
import Mod6WeakOR.CutM6Cert.Cover5_14
import Mod6WeakOR.CutM6Cert.Cover5_15
import Mod6WeakOR.CutM6Cert.Cover5_16
import Mod6WeakOR.CutM6Cert.Cover5_17
import Mod6WeakOR.CutM6Cert.Cover5_18
import Mod6WeakOR.CutM6Cert.Cover5_19
import Mod6WeakOR.CutM6Cert.Cover5_20
import Mod6WeakOR.CutM6Cert.Cover5_21
import Mod6WeakOR.CutM6Cert.Cover5_22
import Mod6WeakOR.CutM6Cert.Cover5_23
import Mod6WeakOR.CutM6Cert.Cover5_24
import Mod6WeakOR.CutM6Cert.Cover5_25
import Mod6WeakOR.CutM6Cert.Cover5_26
import Mod6WeakOR.CutM6Cert.Cover5_27
import Mod6WeakOR.CutM6Cert.Cover5_28
import Mod6WeakOR.CutM6Cert.Cover5_29
import Mod6WeakOR.CutM6Cert.Cover5_30
import Mod6WeakOR.CutM6Cert.Cover5_31
import Mod6WeakOR.CutM6Cert.Cover5_32
import Mod6WeakOR.CutM6Cert.Cover5_33
import Mod6WeakOR.CutM6Cert.Cover5_34
import Mod6WeakOR.CutM6Cert.Cover5_35
import Mod6WeakOR.CutM6Cert.Cover5_36
import Mod6WeakOR.CutM6Cert.Cover5_37
import Mod6WeakOR.CutM6Cert.Cover5_38
import Mod6WeakOR.CutM6Cert.Cover5_39
import Mod6WeakOR.CutM6Cert.Cover5_40
import Mod6WeakOR.CutM6Cert.Cover5_41
import Mod6WeakOR.CutM6Cert.Cover5_42
import Mod6WeakOR.CutM6Cert.Cover5_43
import Mod6WeakOR.CutM6Cert.Cover5_44
import Mod6WeakOR.CutM6Cert.Cover5_45
import Mod6WeakOR.CutM6Cert.Cover5_46

set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

namespace Mod6Statements.CutM6Exact

def cover5Block01 : List (Nat × Nat × Nat) := [
  (0, 8704, 0),
  (0, 8200, 0),
  (0, 8712, 0),
  (256, 8192, 1),
  (256, 286720, 1),
  (256, 287240, 1),
  (512, 8712, 2),
  (512, 270856, 2),
  (512, 25096, 2),
  (0, 16640, 0),
  (0, 264, 0),
  (0, 16648, 0),
  (256, 256, 1),
  (256, 262912, 1),
  (256, 279304, 1),
  (512, 16648, 2),
  (512, 278792, 2),
  (512, 17160, 2),
  (0, 25344, 0),
  (0, 8456, 0),
  (256, 270600, 1),
  (256, 25352, 1),
  (512, 270592, 2),
  (512, 287488, 2),
  (512, 24840, 2),
  (512, 8968, 2),
  (0, 16388, 0),
  (0, 516, 0),
  (0, 16900, 0),
  (256, 4, 1),
  (256, 262156, 1),
  (256, 279052, 1),
  (512, 16900, 2),
  (512, 279044, 2),
  (512, 16908, 2),
  (0, 8708, 0),
  (0, 24588, 0),
  (256, 270852, 1),
  (256, 25100, 1),
  (512, 270340, 2),
  (512, 25092, 2),
  (512, 286732, 2),
  (512, 8716, 2),
  (0, 16644, 0),
  (0, 780, 0),
  (256, 278788, 1),
  (256, 17164, 1),
  (512, 262404, 2),
  (512, 17156, 2),
  (512, 16652, 2),
  (512, 262924, 2),
  (320, 0, 1),
  (320, 16904, 1),
  (320, 279048, 1),
  (576, 262144, 2),
  (576, 16896, 2),
  (576, 16392, 2),
  (576, 520, 2),
  (576, 16904, 2),
  (320, 24576, 1),
  (320, 270848, 1),
  (320, 270344, 1),
  (320, 25096, 1),
  (576, 270336, 2)
]

theorem cover5Block01_ok : ∀ labs bits prev,
    (labs, bits, prev) ∈ cover5Block01 →
    coverUntil 7 keys7 3 5 labs bits prev = true := by
  intro labs bits prev h
  simp only [cover5Block01, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · cases h; exact cover5_0
  · cases h; exact cover5_1
  · cases h; exact cover5_2
  · cases h; exact cover5_3
  · cases h; exact cover5_4
  · cases h; exact cover5_5
  · cases h; exact cover5_6
  · cases h; exact cover5_7
  · cases h; exact cover5_8
  · cases h; exact cover5_9
  · cases h; exact cover5_10
  · cases h; exact cover5_11
  · cases h; exact cover5_12
  · cases h; exact cover5_13
  · cases h; exact cover5_14
  · cases h; exact cover5_15
  · cases h; exact cover5_16
  · cases h; exact cover5_17
  · cases h; exact cover5_18
  · cases h; exact cover5_19
  · cases h; exact cover5_20
  · cases h; exact cover5_21
  · cases h; exact cover5_22
  · cases h; exact cover5_23
  · cases h; exact cover5_24
  · cases h; exact cover5_25
  · cases h; exact cover5_26
  · cases h; exact cover5_27
  · cases h; exact cover5_28
  · cases h; exact cover5_29
  · cases h; exact cover5_30
  · cases h; exact cover5_31
  · cases h; exact cover5_32
  · cases h; exact cover5_33
  · cases h; exact cover5_34
  · cases h; exact cover5_35
  · cases h; exact cover5_36
  · cases h; exact cover5_37
  · cases h; exact cover5_38
  · cases h; exact cover5_39
  · cases h; exact cover5_40
  · cases h; exact cover5_41
  · cases h; exact cover5_42
  · cases h; exact cover5_43
  · cases h; exact cover5_44
  · cases h; exact cover5_45
  · cases h; exact cover5_46
  · cases h; exact cover5_47
  · cases h; exact cover5_48
  · cases h; exact cover5_49
  · cases h; exact cover5_50
  · cases h; exact cover5_51
  · cases h; exact cover5_52
  · cases h; exact cover5_53
  · cases h; exact cover5_54
  · cases h; exact cover5_55
  · cases h; exact cover5_56
  · cases h; exact cover5_57
  · cases h; exact cover5_58
  · cases h; exact cover5_59
  · cases h; exact cover5_60
  · cases h; exact cover5_61
  · cases h; exact cover5_62
  · cases h; exact cover5_63

def cover5Block02 : List (Nat × Nat × Nat) := [
  (576, 8712, 2),
  (320, 278784, 1),
  (320, 768, 1),
  (320, 262408, 1),
  (320, 17160, 1),
  (576, 262400, 2),
  (576, 16648, 2),
  (320, 278532, 1),
  (320, 262660, 1),
  (320, 12, 1),
  (320, 16908, 1),
  (576, 262148, 2),
  (576, 16900, 2),
  (320, 8452, 1),
  (320, 270596, 1),
  (320, 24836, 1),
  (320, 8964, 1),
  (320, 8460, 1),
  (320, 287500, 1),
  (576, 8452, 2),
  (576, 287492, 2),
  (576, 286988, 2),
  (576, 271116, 2),
  (576, 25356, 2),
  (576, 287500, 2),
  (640, 0, 2),
  (640, 262144, 2),
  (640, 279048, 2),
  (640, 286984, 2),
  (640, 271112, 2),
  (640, 25352, 2),
  (640, 287236, 2),
  (640, 270860, 2),
  (640, 25100, 2),
  (640, 279300, 2),
  (640, 278796, 2),
  (640, 17164, 2),
  (640, 270596, 2),
  (640, 25348, 2),
  (640, 24844, 2),
  (640, 8972, 2),
  (640, 25356, 2),
  (0, 262272, 0),
  (0, 136, 0),
  (0, 262280, 0),
  (256, 128, 1),
  (256, 17024, 1),
  (256, 279176, 1),
  (512, 262280, 2),
  (512, 278664, 2),
  (512, 262792, 2),
  (0, 270976, 0),
  (0, 8328, 0),
  (256, 24712, 1),
  (256, 270984, 1),
  (512, 24704, 2),
  (512, 287360, 2),
  (512, 270472, 2),
  (512, 8840, 2),
  (0, 278912, 0),
  (0, 392, 0),
  (256, 278920, 1),
  (256, 904, 1),
  (512, 896, 2)
]

theorem cover5Block02_ok : ∀ labs bits prev,
    (labs, bits, prev) ∈ cover5Block02 →
    coverUntil 7 keys7 3 5 labs bits prev = true := by
  intro labs bits prev h
  simp only [cover5Block02, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · cases h; exact cover5_64
  · cases h; exact cover5_65
  · cases h; exact cover5_66
  · cases h; exact cover5_67
  · cases h; exact cover5_68
  · cases h; exact cover5_69
  · cases h; exact cover5_70
  · cases h; exact cover5_71
  · cases h; exact cover5_72
  · cases h; exact cover5_73
  · cases h; exact cover5_74
  · cases h; exact cover5_75
  · cases h; exact cover5_76
  · cases h; exact cover5_77
  · cases h; exact cover5_78
  · cases h; exact cover5_79
  · cases h; exact cover5_80
  · cases h; exact cover5_81
  · cases h; exact cover5_82
  · cases h; exact cover5_83
  · cases h; exact cover5_84
  · cases h; exact cover5_85
  · cases h; exact cover5_86
  · cases h; exact cover5_87
  · cases h; exact cover5_88
  · cases h; exact cover5_89
  · cases h; exact cover5_90
  · cases h; exact cover5_91
  · cases h; exact cover5_92
  · cases h; exact cover5_93
  · cases h; exact cover5_94
  · cases h; exact cover5_95
  · cases h; exact cover5_96
  · cases h; exact cover5_97
  · cases h; exact cover5_98
  · cases h; exact cover5_99
  · cases h; exact cover5_100
  · cases h; exact cover5_101
  · cases h; exact cover5_102
  · cases h; exact cover5_103
  · cases h; exact cover5_104
  · cases h; exact cover5_105
  · cases h; exact cover5_106
  · cases h; exact cover5_107
  · cases h; exact cover5_108
  · cases h; exact cover5_109
  · cases h; exact cover5_110
  · cases h; exact cover5_111
  · cases h; exact cover5_112
  · cases h; exact cover5_113
  · cases h; exact cover5_114
  · cases h; exact cover5_115
  · cases h; exact cover5_116
  · cases h; exact cover5_117
  · cases h; exact cover5_118
  · cases h; exact cover5_119
  · cases h; exact cover5_120
  · cases h; exact cover5_121
  · cases h; exact cover5_122
  · cases h; exact cover5_123
  · cases h; exact cover5_124
  · cases h; exact cover5_125
  · cases h; exact cover5_126
  · cases h; exact cover5_127

def cover5Block03 : List (Nat × Nat × Nat) := [
  (512, 279424, 2),
  (512, 262536, 2),
  (512, 16776, 2),
  (0, 132, 0),
  (0, 262276, 0),
  (0, 16516, 0),
  (0, 644, 0),
  (0, 140, 0),
  (0, 279180, 0),
  (256, 132, 1),
  (256, 279172, 1),
  (256, 278668, 1),
  (256, 262796, 1),
  (256, 17036, 1),
  (256, 279180, 1),
  (512, 278660, 2),
  (512, 262788, 2),
  (512, 17028, 2),
  (512, 262284, 2),
  (512, 16524, 2),
  (512, 652, 2),
  (0, 270732, 0),
  (0, 25484, 0),
  (256, 270724, 1),
  (256, 287620, 1),
  (256, 24972, 1),
  (256, 9100, 1),
  (512, 25476, 2),
  (512, 8588, 2),
  (320, 278664, 1),
  (320, 262792, 1),
  (320, 17032, 1),
  (576, 279168, 2),
  (576, 136, 2),
  (576, 262280, 2),
  (576, 16520, 2),
  (576, 648, 2),
  (320, 25472, 1),
  (320, 287616, 1),
  (320, 25480, 1),
  (576, 24960, 2),
  (576, 9088, 2),
  (576, 25472, 2),
  (320, 270468, 1),
  (320, 8844, 1),
  (576, 286852, 2),
  (576, 270988, 2),
  (320, 262532, 1),
  (320, 16780, 1),
  (576, 263044, 2),
  (576, 278924, 2),
  (320, 8580, 1),
  (320, 25476, 1),
  (320, 287628, 1),
  (576, 270732, 2),
  (576, 287116, 2),
  (576, 271244, 2),
  (640, 286848, 2),
  (640, 8832, 2),
  (640, 24712, 2),
  (640, 270984, 2),
  (640, 16768, 2),
  (640, 263040, 2),
  (640, 278920, 2)
]

theorem cover5Block03_ok : ∀ labs bits prev,
    (labs, bits, prev) ∈ cover5Block03 →
    coverUntil 7 keys7 3 5 labs bits prev = true := by
  intro labs bits prev h
  simp only [cover5Block03, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · cases h; exact cover5_128
  · cases h; exact cover5_129
  · cases h; exact cover5_130
  · cases h; exact cover5_131
  · cases h; exact cover5_132
  · cases h; exact cover5_133
  · cases h; exact cover5_134
  · cases h; exact cover5_135
  · cases h; exact cover5_136
  · cases h; exact cover5_137
  · cases h; exact cover5_138
  · cases h; exact cover5_139
  · cases h; exact cover5_140
  · cases h; exact cover5_141
  · cases h; exact cover5_142
  · cases h; exact cover5_143
  · cases h; exact cover5_144
  · cases h; exact cover5_145
  · cases h; exact cover5_146
  · cases h; exact cover5_147
  · cases h; exact cover5_148
  · cases h; exact cover5_149
  · cases h; exact cover5_150
  · cases h; exact cover5_151
  · cases h; exact cover5_152
  · cases h; exact cover5_153
  · cases h; exact cover5_154
  · cases h; exact cover5_155
  · cases h; exact cover5_156
  · cases h; exact cover5_157
  · cases h; exact cover5_158
  · cases h; exact cover5_159
  · cases h; exact cover5_160
  · cases h; exact cover5_161
  · cases h; exact cover5_162
  · cases h; exact cover5_163
  · cases h; exact cover5_164
  · cases h; exact cover5_165
  · cases h; exact cover5_166
  · cases h; exact cover5_167
  · cases h; exact cover5_168
  · cases h; exact cover5_169
  · cases h; exact cover5_170
  · cases h; exact cover5_171
  · cases h; exact cover5_172
  · cases h; exact cover5_173
  · cases h; exact cover5_174
  · cases h; exact cover5_175
  · cases h; exact cover5_176
  · cases h; exact cover5_177
  · cases h; exact cover5_178
  · cases h; exact cover5_179
  · cases h; exact cover5_180
  · cases h; exact cover5_181
  · cases h; exact cover5_182
  · cases h; exact cover5_183
  · cases h; exact cover5_184
  · cases h; exact cover5_185
  · cases h; exact cover5_186
  · cases h; exact cover5_187
  · cases h; exact cover5_188
  · cases h; exact cover5_189
  · cases h; exact cover5_190
  · cases h; exact cover5_191

def cover5Block04 : List (Nat × Nat × Nat) := [
  (640, 904, 2),
  (640, 287616, 2),
  (640, 270728, 2),
  (640, 279172, 2),
  (640, 278668, 2),
  (640, 262796, 2),
  (640, 24708, 2),
  (640, 270980, 2),
  (640, 270476, 2),
  (640, 8844, 2),
  (640, 270988, 2),
  (640, 278916, 2),
  (640, 900, 2),
  (640, 262540, 2),
  (640, 16780, 2),
  (640, 278924, 2),
  (0, 262146, 0),
  (0, 514, 0),
  (0, 262658, 0),
  (256, 2, 1),
  (256, 16394, 1),
  (256, 279050, 1),
  (512, 262658, 2),
  (512, 279042, 2),
  (512, 262666, 2),
  (0, 8706, 0),
  (0, 270346, 0),
  (256, 25090, 1),
  (256, 270858, 1),
  (512, 24578, 2),
  (512, 270850, 2),
  (512, 286730, 2),
  (512, 8714, 2),
  (0, 258, 0),
  (0, 262402, 0),
  (0, 16642, 0),
  (0, 770, 0),
  (0, 266, 0),
  (0, 279306, 0),
  (256, 258, 1),
  (256, 279298, 1),
  (256, 278794, 1),
  (256, 262922, 1),
  (256, 17162, 1),
  (256, 279306, 1),
  (512, 278786, 2),
  (512, 262914, 2),
  (512, 17154, 2),
  (512, 262410, 2),
  (512, 16650, 2),
  (512, 778, 2),
  (0, 278534, 0),
  (0, 518, 0),
  (256, 279046, 1),
  (256, 526, 1),
  (512, 262662, 2),
  (512, 16902, 2),
  (512, 14, 2),
  (512, 278542, 2),
  (0, 271110, 0),
  (0, 25358, 0),
  (256, 270598, 1),
  (256, 25350, 1),
  (256, 286990, 1)
]

theorem cover5Block04_ok : ∀ labs bits prev,
    (labs, bits, prev) ∈ cover5Block04 →
    coverUntil 7 keys7 3 5 labs bits prev = true := by
  intro labs bits prev h
  simp only [cover5Block04, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · cases h; exact cover5_192
  · cases h; exact cover5_193
  · cases h; exact cover5_194
  · cases h; exact cover5_195
  · cases h; exact cover5_196
  · cases h; exact cover5_197
  · cases h; exact cover5_198
  · cases h; exact cover5_199
  · cases h; exact cover5_200
  · cases h; exact cover5_201
  · cases h; exact cover5_202
  · cases h; exact cover5_203
  · cases h; exact cover5_204
  · cases h; exact cover5_205
  · cases h; exact cover5_206
  · cases h; exact cover5_207
  · cases h; exact cover5_208
  · cases h; exact cover5_209
  · cases h; exact cover5_210
  · cases h; exact cover5_211
  · cases h; exact cover5_212
  · cases h; exact cover5_213
  · cases h; exact cover5_214
  · cases h; exact cover5_215
  · cases h; exact cover5_216
  · cases h; exact cover5_217
  · cases h; exact cover5_218
  · cases h; exact cover5_219
  · cases h; exact cover5_220
  · cases h; exact cover5_221
  · cases h; exact cover5_222
  · cases h; exact cover5_223
  · cases h; exact cover5_224
  · cases h; exact cover5_225
  · cases h; exact cover5_226
  · cases h; exact cover5_227
  · cases h; exact cover5_228
  · cases h; exact cover5_229
  · cases h; exact cover5_230
  · cases h; exact cover5_231
  · cases h; exact cover5_232
  · cases h; exact cover5_233
  · cases h; exact cover5_234
  · cases h; exact cover5_235
  · cases h; exact cover5_236
  · cases h; exact cover5_237
  · cases h; exact cover5_238
  · cases h; exact cover5_239
  · cases h; exact cover5_240
  · cases h; exact cover5_241
  · cases h; exact cover5_242
  · cases h; exact cover5_243
  · cases h; exact cover5_244
  · cases h; exact cover5_245
  · cases h; exact cover5_246
  · cases h; exact cover5_247
  · cases h; exact cover5_248
  · cases h; exact cover5_249
  · cases h; exact cover5_250
  · cases h; exact cover5_251
  · cases h; exact cover5_252
  · cases h; exact cover5_253
  · cases h; exact cover5_254
  · cases h; exact cover5_255

def cover5Block05 : List (Nat × Nat × Nat) := [
  (256, 8974, 1),
  (512, 8966, 2),
  (512, 24846, 2),
  (320, 279042, 1),
  (320, 262666, 1),
  (320, 16906, 1),
  (576, 514, 2),
  (576, 262658, 2),
  (576, 16898, 2),
  (576, 278538, 2),
  (576, 522, 2),
  (320, 270594, 1),
  (320, 8970, 1),
  (576, 286978, 2),
  (576, 271114, 2),
  (320, 24590, 1),
  (320, 286734, 1),
  (320, 25102, 1),
  (576, 24582, 2),
  (576, 8206, 2),
  (576, 24590, 2),
  (320, 262406, 1),
  (320, 17158, 1),
  (576, 279302, 2),
  (576, 262414, 2),
  (320, 8454, 1),
  (320, 24846, 1),
  (320, 287502, 1),
  (576, 271110, 2),
  (576, 287494, 2),
  (576, 271118, 2),
  (640, 286722, 2),
  (640, 25090, 2),
  (640, 8202, 2),
  (640, 270858, 2),
  (640, 279298, 2),
  (640, 278794, 2),
  (640, 262922, 2),
  (640, 24834, 2),
  (640, 271106, 2),
  (640, 270602, 2),
  (640, 8970, 2),
  (640, 271114, 2),
  (640, 16390, 2),
  (640, 279046, 2),
  (640, 262158, 2),
  (640, 526, 2),
  (640, 270854, 2),
  (640, 286734, 2),
  (640, 278790, 2),
  (640, 262918, 2),
  (640, 17158, 2),
  (640, 279302, 2),
  (640, 270, 2),
  (0, 262274, 0),
  (0, 650, 0),
  (256, 278658, 1),
  (256, 262794, 1),
  (512, 16514, 2),
  (512, 262786, 2),
  (512, 262282, 2),
  (512, 17034, 2),
  (0, 24970, 0),
  (0, 271242, 0)
]

theorem cover5Block05_ok : ∀ labs bits prev,
    (labs, bits, prev) ∈ cover5Block05 →
    coverUntil 7 keys7 3 5 labs bits prev = true := by
  intro labs bits prev h
  simp only [cover5Block05, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · cases h; exact cover5_256
  · cases h; exact cover5_257
  · cases h; exact cover5_258
  · cases h; exact cover5_259
  · cases h; exact cover5_260
  · cases h; exact cover5_261
  · cases h; exact cover5_262
  · cases h; exact cover5_263
  · cases h; exact cover5_264
  · cases h; exact cover5_265
  · cases h; exact cover5_266
  · cases h; exact cover5_267
  · cases h; exact cover5_268
  · cases h; exact cover5_269
  · cases h; exact cover5_270
  · cases h; exact cover5_271
  · cases h; exact cover5_272
  · cases h; exact cover5_273
  · cases h; exact cover5_274
  · cases h; exact cover5_275
  · cases h; exact cover5_276
  · cases h; exact cover5_277
  · cases h; exact cover5_278
  · cases h; exact cover5_279
  · cases h; exact cover5_280
  · cases h; exact cover5_281
  · cases h; exact cover5_282
  · cases h; exact cover5_283
  · cases h; exact cover5_284
  · cases h; exact cover5_285
  · cases h; exact cover5_286
  · cases h; exact cover5_287
  · cases h; exact cover5_288
  · cases h; exact cover5_289
  · cases h; exact cover5_290
  · cases h; exact cover5_291
  · cases h; exact cover5_292
  · cases h; exact cover5_293
  · cases h; exact cover5_294
  · cases h; exact cover5_295
  · cases h; exact cover5_296
  · cases h; exact cover5_297
  · cases h; exact cover5_298
  · cases h; exact cover5_299
  · cases h; exact cover5_300
  · cases h; exact cover5_301
  · cases h; exact cover5_302
  · cases h; exact cover5_303
  · cases h; exact cover5_304
  · cases h; exact cover5_305
  · cases h; exact cover5_306
  · cases h; exact cover5_307
  · cases h; exact cover5_308
  · cases h; exact cover5_309
  · cases h; exact cover5_310
  · cases h; exact cover5_311
  · cases h; exact cover5_312
  · cases h; exact cover5_313
  · cases h; exact cover5_314
  · cases h; exact cover5_315
  · cases h; exact cover5_316
  · cases h; exact cover5_317
  · cases h; exact cover5_318
  · cases h; exact cover5_319

def cover5Block06 : List (Nat × Nat × Nat) := [
  (256, 24962, 1),
  (256, 287618, 1),
  (256, 270730, 1),
  (256, 9098, 1),
  (512, 271234, 2),
  (512, 8586, 2),
  (0, 25222, 0),
  (0, 270990, 0),
  (256, 24710, 1),
  (256, 270982, 1),
  (256, 286862, 1),
  (256, 8846, 1),
  (512, 8838, 2),
  (512, 270478, 2),
  (0, 390, 0),
  (0, 279430, 0),
  (0, 278926, 0),
  (0, 263054, 0),
  (0, 17294, 0),
  (0, 279438, 0),
  (256, 278918, 1),
  (256, 263046, 1),
  (256, 17286, 1),
  (256, 262542, 1),
  (256, 16782, 1),
  (256, 910, 1),
  (512, 390, 2),
  (512, 262534, 2),
  (512, 16774, 2),
  (512, 902, 2),
  (512, 398, 2),
  (512, 279438, 2),
  (0, 9102, 0),
  (0, 271246, 0),
  (0, 25486, 0),
  (256, 9094, 1),
  (256, 8590, 1),
  (256, 9102, 1),
  (512, 8582, 2),
  (512, 287110, 2),
  (512, 287630, 2),
  (320, 24706, 1),
  (320, 8842, 1),
  (576, 286850, 2),
  (576, 25226, 2),
  (320, 279426, 1),
  (320, 394, 1),
  (320, 262538, 1),
  (320, 16778, 1),
  (320, 906, 1),
  (576, 386, 2),
  (576, 394, 2),
  (576, 279434, 2),
  (320, 271234, 1),
  (320, 25474, 1),
  (320, 8586, 1),
  (320, 287114, 1),
  (576, 287106, 2),
  (576, 9090, 2),
  (320, 646, 1),
  (320, 262790, 1),
  (320, 17030, 1),
  (320, 278670, 1),
  (320, 654, 1)
]

theorem cover5Block06_ok : ∀ labs bits prev,
    (labs, bits, prev) ∈ cover5Block06 →
    coverUntil 7 keys7 3 5 labs bits prev = true := by
  intro labs bits prev h
  simp only [cover5Block06, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · cases h; exact cover5_320
  · cases h; exact cover5_321
  · cases h; exact cover5_322
  · cases h; exact cover5_323
  · cases h; exact cover5_324
  · cases h; exact cover5_325
  · cases h; exact cover5_326
  · cases h; exact cover5_327
  · cases h; exact cover5_328
  · cases h; exact cover5_329
  · cases h; exact cover5_330
  · cases h; exact cover5_331
  · cases h; exact cover5_332
  · cases h; exact cover5_333
  · cases h; exact cover5_334
  · cases h; exact cover5_335
  · cases h; exact cover5_336
  · cases h; exact cover5_337
  · cases h; exact cover5_338
  · cases h; exact cover5_339
  · cases h; exact cover5_340
  · cases h; exact cover5_341
  · cases h; exact cover5_342
  · cases h; exact cover5_343
  · cases h; exact cover5_344
  · cases h; exact cover5_345
  · cases h; exact cover5_346
  · cases h; exact cover5_347
  · cases h; exact cover5_348
  · cases h; exact cover5_349
  · cases h; exact cover5_350
  · cases h; exact cover5_351
  · cases h; exact cover5_352
  · cases h; exact cover5_353
  · cases h; exact cover5_354
  · cases h; exact cover5_355
  · cases h; exact cover5_356
  · cases h; exact cover5_357
  · cases h; exact cover5_358
  · cases h; exact cover5_359
  · cases h; exact cover5_360
  · cases h; exact cover5_361
  · cases h; exact cover5_362
  · cases h; exact cover5_363
  · cases h; exact cover5_364
  · cases h; exact cover5_365
  · cases h; exact cover5_366
  · cases h; exact cover5_367
  · cases h; exact cover5_368
  · cases h; exact cover5_369
  · cases h; exact cover5_370
  · cases h; exact cover5_371
  · cases h; exact cover5_372
  · cases h; exact cover5_373
  · cases h; exact cover5_374
  · cases h; exact cover5_375
  · cases h; exact cover5_376
  · cases h; exact cover5_377
  · cases h; exact cover5_378
  · cases h; exact cover5_379
  · cases h; exact cover5_380
  · cases h; exact cover5_381
  · cases h; exact cover5_382
  · cases h; exact cover5_383

def cover5Block07 : List (Nat × Nat × Nat) := [
  (576, 134, 2),
  (576, 646, 2),
  (576, 279182, 2),
  (320, 8838, 1),
  (320, 287366, 1),
  (320, 270478, 1),
  (320, 24718, 1),
  (576, 286854, 2),
  (576, 8334, 2),
  (320, 16774, 1),
  (320, 902, 1),
  (320, 398, 1),
  (576, 390, 2),
  (576, 17294, 2),
  (576, 279438, 2),
  (640, 130, 2),
  (640, 278658, 2),
  (640, 279178, 2),
  (640, 270466, 2),
  (640, 24706, 2),
  (640, 286850, 2),
  (640, 262538, 2),
  (640, 17290, 2),
  (640, 262790, 2),
  (640, 17038, 2),
  (640, 270726, 2),
  (640, 9094, 2),
  (640, 8590, 2),
  (336, 520, 1),
  (336, 262664, 1),
  (336, 16904, 1),
  (592, 512, 2),
  (592, 8, 2),
  (592, 520, 2),
  (336, 25344, 1),
  (336, 286984, 1),
  (592, 286976, 2),
  (592, 8960, 2),
  (592, 24840, 2),
  (592, 271112, 2),
  (336, 287236, 1),
  (336, 24588, 1),
  (592, 286724, 2),
  (592, 25092, 2),
  (592, 8204, 2),
  (592, 270860, 2),
  (336, 260, 1),
  (336, 262404, 1),
  (336, 279308, 1),
  (592, 279300, 2),
  (592, 278796, 2),
  (592, 262924, 2),
  (336, 8452, 1),
  (336, 271116, 1),
  (336, 287500, 1),
  (592, 24836, 2),
  (592, 271108, 2),
  (592, 270604, 2),
  (592, 8972, 2),
  (592, 271116, 2),
  (656, 24576, 2),
  (656, 286720, 2),
  (656, 25088, 2),
  (656, 24584, 2)
]

theorem cover5Block07_ok : ∀ labs bits prev,
    (labs, bits, prev) ∈ cover5Block07 →
    coverUntil 7 keys7 3 5 labs bits prev = true := by
  intro labs bits prev h
  simp only [cover5Block07, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · cases h; exact cover5_384
  · cases h; exact cover5_385
  · cases h; exact cover5_386
  · cases h; exact cover5_387
  · cases h; exact cover5_388
  · cases h; exact cover5_389
  · cases h; exact cover5_390
  · cases h; exact cover5_391
  · cases h; exact cover5_392
  · cases h; exact cover5_393
  · cases h; exact cover5_394
  · cases h; exact cover5_395
  · cases h; exact cover5_396
  · cases h; exact cover5_397
  · cases h; exact cover5_398
  · cases h; exact cover5_399
  · cases h; exact cover5_400
  · cases h; exact cover5_401
  · cases h; exact cover5_402
  · cases h; exact cover5_403
  · cases h; exact cover5_404
  · cases h; exact cover5_405
  · cases h; exact cover5_406
  · cases h; exact cover5_407
  · cases h; exact cover5_408
  · cases h; exact cover5_409
  · cases h; exact cover5_410
  · cases h; exact cover5_411
  · cases h; exact cover5_412
  · cases h; exact cover5_413
  · cases h; exact cover5_414
  · cases h; exact cover5_415
  · cases h; exact cover5_416
  · cases h; exact cover5_417
  · cases h; exact cover5_418
  · cases h; exact cover5_419
  · cases h; exact cover5_420
  · cases h; exact cover5_421
  · cases h; exact cover5_422
  · cases h; exact cover5_423
  · cases h; exact cover5_424
  · cases h; exact cover5_425
  · cases h; exact cover5_426
  · cases h; exact cover5_427
  · cases h; exact cover5_428
  · cases h; exact cover5_429
  · cases h; exact cover5_430
  · cases h; exact cover5_431
  · cases h; exact cover5_432
  · cases h; exact cover5_433
  · cases h; exact cover5_434
  · cases h; exact cover5_435
  · cases h; exact cover5_436
  · cases h; exact cover5_437
  · cases h; exact cover5_438
  · cases h; exact cover5_439
  · cases h; exact cover5_440
  · cases h; exact cover5_441
  · cases h; exact cover5_442
  · cases h; exact cover5_443
  · cases h; exact cover5_444
  · cases h; exact cover5_445
  · cases h; exact cover5_446
  · cases h; exact cover5_447

def cover5Block08 : List (Nat × Nat × Nat) := [
  (656, 270856, 2),
  (656, 262408, 2),
  (656, 278792, 2),
  (656, 262920, 2),
  (656, 24832, 2),
  (656, 287488, 2),
  (656, 270600, 2),
  (656, 8968, 2),
  (656, 262660, 2),
  (656, 279044, 2),
  (656, 262668, 2),
  (656, 24580, 2),
  (656, 270852, 2),
  (656, 286732, 2),
  (656, 8716, 2),
  (656, 278788, 2),
  (656, 262916, 2),
  (656, 17156, 2),
  (656, 262412, 2),
  (656, 16652, 2),
  (656, 780, 2),
  (336, 270976, 1),
  (336, 286856, 1),
  (592, 286848, 2),
  (592, 8832, 2),
  (592, 270472, 2),
  (592, 25224, 2),
  (336, 278912, 1),
  (336, 263040, 1),
  (336, 17280, 1),
  (336, 279424, 1),
  (336, 392, 1),
  (592, 262528, 2),
  (592, 16768, 2),
  (592, 896, 2),
  (336, 9088, 1),
  (336, 271232, 1),
  (336, 25472, 1),
  (336, 287112, 1),
  (336, 9096, 1),
  (592, 8576, 2),
  (592, 9088, 2),
  (592, 287624, 2),
  (336, 644, 1),
  (336, 140, 1),
  (336, 652, 1),
  (592, 132, 2),
  (592, 278660, 2),
  (592, 279180, 2),
  (336, 286852, 1),
  (336, 287364, 1),
  (336, 286860, 1),
  (592, 270468, 2),
  (592, 24708, 2),
  (592, 286852, 2),
  (336, 17284, 1),
  (336, 396, 1),
  (592, 262540, 2),
  (592, 17292, 2),
  (656, 278656, 2),
  (656, 640, 2),
  (656, 270464, 2),
  (656, 24704, 2),
  (656, 8328, 2)
]

theorem cover5Block08_ok : ∀ labs bits prev,
    (labs, bits, prev) ∈ cover5Block08 →
    coverUntil 7 keys7 3 5 labs bits prev = true := by
  intro labs bits prev h
  simp only [cover5Block08, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · cases h; exact cover5_448
  · cases h; exact cover5_449
  · cases h; exact cover5_450
  · cases h; exact cover5_451
  · cases h; exact cover5_452
  · cases h; exact cover5_453
  · cases h; exact cover5_454
  · cases h; exact cover5_455
  · cases h; exact cover5_456
  · cases h; exact cover5_457
  · cases h; exact cover5_458
  · cases h; exact cover5_459
  · cases h; exact cover5_460
  · cases h; exact cover5_461
  · cases h; exact cover5_462
  · cases h; exact cover5_463
  · cases h; exact cover5_464
  · cases h; exact cover5_465
  · cases h; exact cover5_466
  · cases h; exact cover5_467
  · cases h; exact cover5_468
  · cases h; exact cover5_469
  · cases h; exact cover5_470
  · cases h; exact cover5_471
  · cases h; exact cover5_472
  · cases h; exact cover5_473
  · cases h; exact cover5_474
  · cases h; exact cover5_475
  · cases h; exact cover5_476
  · cases h; exact cover5_477
  · cases h; exact cover5_478
  · cases h; exact cover5_479
  · cases h; exact cover5_480
  · cases h; exact cover5_481
  · cases h; exact cover5_482
  · cases h; exact cover5_483
  · cases h; exact cover5_484
  · cases h; exact cover5_485
  · cases h; exact cover5_486
  · cases h; exact cover5_487
  · cases h; exact cover5_488
  · cases h; exact cover5_489
  · cases h; exact cover5_490
  · cases h; exact cover5_491
  · cases h; exact cover5_492
  · cases h; exact cover5_493
  · cases h; exact cover5_494
  · cases h; exact cover5_495
  · cases h; exact cover5_496
  · cases h; exact cover5_497
  · cases h; exact cover5_498
  · cases h; exact cover5_499
  · cases h; exact cover5_500
  · cases h; exact cover5_501
  · cases h; exact cover5_502
  · cases h; exact cover5_503
  · cases h; exact cover5_504
  · cases h; exact cover5_505
  · cases h; exact cover5_506
  · cases h; exact cover5_507
  · cases h; exact cover5_508
  · cases h; exact cover5_509
  · cases h; exact cover5_510
  · cases h; exact cover5_511

def cover5Block09 : List (Nat × Nat × Nat) := [
  (656, 384, 2),
  (656, 262536, 2),
  (656, 279432, 2),
  (656, 16516, 2),
  (656, 262788, 2),
  (656, 262284, 2),
  (656, 17036, 2),
  (656, 271236, 2),
  (656, 8588, 2),
  (336, 287234, 1),
  (336, 270346, 1),
  (592, 286722, 2),
  (592, 270850, 2),
  (592, 8202, 2),
  (592, 25098, 2),
  (336, 770, 1),
  (336, 266, 1),
  (336, 778, 1),
  (592, 258, 2),
  (592, 278786, 2),
  (592, 279306, 2),
  (336, 286978, 1),
  (336, 287490, 1),
  (336, 286986, 1),
  (592, 270594, 2),
  (592, 24834, 2),
  (592, 286978, 2),
  (336, 278534, 1),
  (336, 518, 1),
  (336, 262158, 1),
  (336, 16398, 1),
  (336, 278542, 1),
  (592, 262150, 2),
  (592, 16390, 2),
  (592, 14, 2),
  (336, 287238, 1),
  (336, 8206, 1),
  (336, 270350, 1),
  (336, 24590, 1),
  (336, 8718, 1),
  (592, 8198, 2),
  (592, 8206, 2),
  (592, 287246, 2),
  (336, 774, 1),
  (336, 16654, 1),
  (592, 262918, 2),
  (592, 17166, 2),
  (656, 278530, 2),
  (656, 10, 2),
  (656, 270338, 2),
  (656, 24578, 2),
  (656, 8706, 2),
  (656, 16642, 2),
  (656, 262914, 2),
  (656, 262410, 2),
  (656, 17162, 2),
  (656, 6, 2),
  (656, 262662, 2),
  (656, 279054, 2),
  (656, 8966, 2),
  (656, 270606, 2),
  (336, 130, 1),
  (336, 16514, 1),
  (336, 279178, 1)
]

theorem cover5Block09_ok : ∀ labs bits prev,
    (labs, bits, prev) ∈ cover5Block09 →
    coverUntil 7 keys7 3 5 labs bits prev = true := by
  intro labs bits prev h
  simp only [cover5Block09, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · cases h; exact cover5_512
  · cases h; exact cover5_513
  · cases h; exact cover5_514
  · cases h; exact cover5_515
  · cases h; exact cover5_516
  · cases h; exact cover5_517
  · cases h; exact cover5_518
  · cases h; exact cover5_519
  · cases h; exact cover5_520
  · cases h; exact cover5_521
  · cases h; exact cover5_522
  · cases h; exact cover5_523
  · cases h; exact cover5_524
  · cases h; exact cover5_525
  · cases h; exact cover5_526
  · cases h; exact cover5_527
  · cases h; exact cover5_528
  · cases h; exact cover5_529
  · cases h; exact cover5_530
  · cases h; exact cover5_531
  · cases h; exact cover5_532
  · cases h; exact cover5_533
  · cases h; exact cover5_534
  · cases h; exact cover5_535
  · cases h; exact cover5_536
  · cases h; exact cover5_537
  · cases h; exact cover5_538
  · cases h; exact cover5_539
  · cases h; exact cover5_540
  · cases h; exact cover5_541
  · cases h; exact cover5_542
  · cases h; exact cover5_543
  · cases h; exact cover5_544
  · cases h; exact cover5_545
  · cases h; exact cover5_546
  · cases h; exact cover5_547
  · cases h; exact cover5_548
  · cases h; exact cover5_549
  · cases h; exact cover5_550
  · cases h; exact cover5_551
  · cases h; exact cover5_552
  · cases h; exact cover5_553
  · cases h; exact cover5_554
  · cases h; exact cover5_555
  · cases h; exact cover5_556
  · cases h; exact cover5_557
  · cases h; exact cover5_558
  · cases h; exact cover5_559
  · cases h; exact cover5_560
  · cases h; exact cover5_561
  · cases h; exact cover5_562
  · cases h; exact cover5_563
  · cases h; exact cover5_564
  · cases h; exact cover5_565
  · cases h; exact cover5_566
  · cases h; exact cover5_567
  · cases h; exact cover5_568
  · cases h; exact cover5_569
  · cases h; exact cover5_570
  · cases h; exact cover5_571
  · cases h; exact cover5_572
  · cases h; exact cover5_573
  · cases h; exact cover5_574
  · cases h; exact cover5_575

def cover5Block10 : List (Nat × Nat × Nat) := [
  (592, 279170, 2),
  (592, 278666, 2),
  (592, 17034, 2),
  (336, 8322, 1),
  (336, 25226, 1),
  (336, 287370, 1),
  (592, 270466, 2),
  (592, 25218, 2),
  (592, 24714, 2),
  (592, 8842, 2),
  (592, 25226, 2),
  (336, 263042, 1),
  (336, 394, 1),
  (592, 16778, 2),
  (592, 263050, 2),
  (336, 646, 1),
  (336, 262286, 1),
  (592, 17030, 2),
  (592, 262798, 2),
  (336, 270726, 1),
  (336, 24966, 1),
  (336, 287110, 1),
  (592, 8582, 2),
  (592, 9102, 2),
  (592, 287630, 2),
  (656, 262274, 2),
  (656, 17026, 2),
  (656, 16522, 2),
  (656, 262794, 2),
  (656, 8578, 2),
  (656, 287114, 2),
  (656, 287626, 2),
  (656, 8326, 2),
  (656, 287366, 2),
  (656, 287374, 2),
  (656, 262534, 2),
  (656, 910, 2),
  (656, 287622, 2),
  (656, 287118, 2),
  (656, 25486, 2),
  (672, 262144, 2),
  (672, 16384, 2),
  (672, 278528, 2),
  (672, 8192, 2),
  (672, 270336, 2),
  (672, 24576, 2),
  (672, 8704, 2),
  (672, 8200, 2),
  (672, 287240, 2),
  (672, 16640, 2),
  (672, 262408, 2),
  (672, 16388, 2),
  (672, 262660, 2),
  (672, 286980, 2),
  (672, 25356, 2),
  (672, 262272, 2),
  (672, 16520, 2),
  (672, 287112, 2),
  (672, 9096, 2),
  (672, 8324, 2),
  (672, 287364, 2),
  (672, 286860, 2),
  (672, 270988, 2),
  (672, 25228, 2)
]

theorem cover5Block10_ok : ∀ labs bits prev,
    (labs, bits, prev) ∈ cover5Block10 →
    coverUntil 7 keys7 3 5 labs bits prev = true := by
  intro labs bits prev h
  simp only [cover5Block10, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · cases h; exact cover5_576
  · cases h; exact cover5_577
  · cases h; exact cover5_578
  · cases h; exact cover5_579
  · cases h; exact cover5_580
  · cases h; exact cover5_581
  · cases h; exact cover5_582
  · cases h; exact cover5_583
  · cases h; exact cover5_584
  · cases h; exact cover5_585
  · cases h; exact cover5_586
  · cases h; exact cover5_587
  · cases h; exact cover5_588
  · cases h; exact cover5_589
  · cases h; exact cover5_590
  · cases h; exact cover5_591
  · cases h; exact cover5_592
  · cases h; exact cover5_593
  · cases h; exact cover5_594
  · cases h; exact cover5_595
  · cases h; exact cover5_596
  · cases h; exact cover5_597
  · cases h; exact cover5_598
  · cases h; exact cover5_599
  · cases h; exact cover5_600
  · cases h; exact cover5_601
  · cases h; exact cover5_602
  · cases h; exact cover5_603
  · cases h; exact cover5_604
  · cases h; exact cover5_605
  · cases h; exact cover5_606
  · cases h; exact cover5_607
  · cases h; exact cover5_608
  · cases h; exact cover5_609
  · cases h; exact cover5_610
  · cases h; exact cover5_611
  · cases h; exact cover5_612
  · cases h; exact cover5_613
  · cases h; exact cover5_614
  · cases h; exact cover5_615
  · cases h; exact cover5_616
  · cases h; exact cover5_617
  · cases h; exact cover5_618
  · cases h; exact cover5_619
  · cases h; exact cover5_620
  · cases h; exact cover5_621
  · cases h; exact cover5_622
  · cases h; exact cover5_623
  · cases h; exact cover5_624
  · cases h; exact cover5_625
  · cases h; exact cover5_626
  · cases h; exact cover5_627
  · cases h; exact cover5_628
  · cases h; exact cover5_629
  · cases h; exact cover5_630
  · cases h; exact cover5_631
  · cases h; exact cover5_632
  · cases h; exact cover5_633
  · cases h; exact cover5_634
  · cases h; exact cover5_635
  · cases h; exact cover5_636
  · cases h; exact cover5_637
  · cases h; exact cover5_638
  · cases h; exact cover5_639

def cover5Block11 : List (Nat × Nat × Nat) := [
  (672, 287372, 2),
  (672, 17284, 2),
  (672, 278924, 2),
  (672, 24972, 2),
  (672, 287116, 2),
  (672, 25484, 2),
  (672, 262146, 2),
  (672, 16898, 2),
  (672, 8450, 2),
  (672, 287490, 2),
  (672, 286986, 2),
  (672, 271114, 2),
  (672, 25354, 2),
  (672, 287498, 2),
  (672, 287238, 2),
  (672, 8718, 2),
  (672, 279302, 2),
  (672, 16654, 2),
  (672, 25350, 2),
  (672, 287494, 2),
  (672, 25358, 2),
  (672, 286850, 2),
  (672, 270986, 2),
  (672, 263042, 2),
  (672, 278922, 2),
  (672, 270730, 2),
  (672, 287114, 2),
  (672, 271242, 2),
  (672, 279174, 2),
  (672, 262286, 2),
  (672, 270982, 2),
  (672, 287366, 2),
  (672, 270990, 2),
  (672, 278918, 2),
  (672, 279430, 2),
  (672, 278926, 2),
  (0, 262145, 0),
  (0, 16385, 0),
  (0, 278529, 0),
  (256, 1, 1),
  (256, 521, 1),
  (256, 279049, 1),
  (512, 278529, 2),
  (512, 279041, 2),
  (512, 278537, 2),
  (0, 8193, 0),
  (0, 270337, 0),
  (0, 24577, 0),
  (0, 8705, 0),
  (0, 8201, 0),
  (0, 287241, 0),
  (256, 8193, 1),
  (256, 287233, 1),
  (256, 286729, 1),
  (256, 270857, 1),
  (256, 25097, 1),
  (256, 287241, 1),
  (512, 286721, 2),
  (512, 270849, 2),
  (512, 25089, 2),
  (512, 270345, 2),
  (512, 24585, 2),
  (512, 8713, 2),
  (0, 16641, 0)
]

theorem cover5Block11_ok : ∀ labs bits prev,
    (labs, bits, prev) ∈ cover5Block11 →
    coverUntil 7 keys7 3 5 labs bits prev = true := by
  intro labs bits prev h
  simp only [cover5Block11, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · cases h; exact cover5_640
  · cases h; exact cover5_641
  · cases h; exact cover5_642
  · cases h; exact cover5_643
  · cases h; exact cover5_644
  · cases h; exact cover5_645
  · cases h; exact cover5_646
  · cases h; exact cover5_647
  · cases h; exact cover5_648
  · cases h; exact cover5_649
  · cases h; exact cover5_650
  · cases h; exact cover5_651
  · cases h; exact cover5_652
  · cases h; exact cover5_653
  · cases h; exact cover5_654
  · cases h; exact cover5_655
  · cases h; exact cover5_656
  · cases h; exact cover5_657
  · cases h; exact cover5_658
  · cases h; exact cover5_659
  · cases h; exact cover5_660
  · cases h; exact cover5_661
  · cases h; exact cover5_662
  · cases h; exact cover5_663
  · cases h; exact cover5_664
  · cases h; exact cover5_665
  · cases h; exact cover5_666
  · cases h; exact cover5_667
  · cases h; exact cover5_668
  · cases h; exact cover5_669
  · cases h; exact cover5_670
  · cases h; exact cover5_671
  · cases h; exact cover5_672
  · cases h; exact cover5_673
  · cases h; exact cover5_674
  · cases h; exact cover5_675
  · cases h; exact cover5_676
  · cases h; exact cover5_677
  · cases h; exact cover5_678
  · cases h; exact cover5_679
  · cases h; exact cover5_680
  · cases h; exact cover5_681
  · cases h; exact cover5_682
  · cases h; exact cover5_683
  · cases h; exact cover5_684
  · cases h; exact cover5_685
  · cases h; exact cover5_686
  · cases h; exact cover5_687
  · cases h; exact cover5_688
  · cases h; exact cover5_689
  · cases h; exact cover5_690
  · cases h; exact cover5_691
  · cases h; exact cover5_692
  · cases h; exact cover5_693
  · cases h; exact cover5_694
  · cases h; exact cover5_695
  · cases h; exact cover5_696
  · cases h; exact cover5_697
  · cases h; exact cover5_698
  · cases h; exact cover5_699
  · cases h; exact cover5_700
  · cases h; exact cover5_701
  · cases h; exact cover5_702
  · cases h; exact cover5_703

def cover5Block12 : List (Nat × Nat × Nat) := [
  (0, 262409, 0),
  (256, 17153, 1),
  (256, 278793, 1),
  (512, 278785, 2),
  (512, 769, 2),
  (512, 16649, 2),
  (512, 262921, 2),
  (0, 16389, 0),
  (0, 262661, 0),
  (256, 279045, 1),
  (256, 16397, 1),
  (512, 278533, 2),
  (512, 16901, 2),
  (512, 13, 2),
  (512, 262669, 2),
  (0, 286981, 0),
  (0, 25357, 0),
  (256, 270597, 1),
  (256, 25349, 1),
  (256, 24845, 1),
  (256, 271117, 1),
  (512, 24837, 2),
  (512, 8973, 2),
  (320, 279041, 1),
  (320, 278537, 1),
  (320, 16905, 1),
  (576, 16385, 2),
  (576, 278529, 2),
  (576, 16897, 2),
  (576, 16393, 2),
  (576, 262665, 2),
  (320, 270593, 1),
  (320, 24841, 1),
  (576, 271105, 2),
  (576, 286985, 2),
  (320, 270341, 1),
  (320, 25093, 1),
  (576, 287237, 2),
  (576, 270349, 2),
  (320, 781, 1),
  (320, 262925, 1),
  (320, 17165, 1),
  (576, 773, 2),
  (576, 269, 2),
  (576, 781, 2),
  (320, 8453, 1),
  (320, 8973, 1),
  (320, 287501, 1),
  (576, 286981, 2),
  (576, 287493, 2),
  (576, 286989, 2),
  (640, 287233, 2),
  (640, 286729, 2),
  (640, 270857, 2),
  (640, 262913, 2),
  (640, 17153, 2),
  (640, 265, 2),
  (640, 278793, 2),
  (640, 286977, 2),
  (640, 8961, 2),
  (640, 270601, 2),
  (640, 24841, 2),
  (640, 286985, 2),
  (640, 517, 2)
]

theorem cover5Block12_ok : ∀ labs bits prev,
    (labs, bits, prev) ∈ cover5Block12 →
    coverUntil 7 keys7 3 5 labs bits prev = true := by
  intro labs bits prev h
  simp only [cover5Block12, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · cases h; exact cover5_704
  · cases h; exact cover5_705
  · cases h; exact cover5_706
  · cases h; exact cover5_707
  · cases h; exact cover5_708
  · cases h; exact cover5_709
  · cases h; exact cover5_710
  · cases h; exact cover5_711
  · cases h; exact cover5_712
  · cases h; exact cover5_713
  · cases h; exact cover5_714
  · cases h; exact cover5_715
  · cases h; exact cover5_716
  · cases h; exact cover5_717
  · cases h; exact cover5_718
  · cases h; exact cover5_719
  · cases h; exact cover5_720
  · cases h; exact cover5_721
  · cases h; exact cover5_722
  · cases h; exact cover5_723
  · cases h; exact cover5_724
  · cases h; exact cover5_725
  · cases h; exact cover5_726
  · cases h; exact cover5_727
  · cases h; exact cover5_728
  · cases h; exact cover5_729
  · cases h; exact cover5_730
  · cases h; exact cover5_731
  · cases h; exact cover5_732
  · cases h; exact cover5_733
  · cases h; exact cover5_734
  · cases h; exact cover5_735
  · cases h; exact cover5_736
  · cases h; exact cover5_737
  · cases h; exact cover5_738
  · cases h; exact cover5_739
  · cases h; exact cover5_740
  · cases h; exact cover5_741
  · cases h; exact cover5_742
  · cases h; exact cover5_743
  · cases h; exact cover5_744
  · cases h; exact cover5_745
  · cases h; exact cover5_746
  · cases h; exact cover5_747
  · cases h; exact cover5_748
  · cases h; exact cover5_749
  · cases h; exact cover5_750
  · cases h; exact cover5_751
  · cases h; exact cover5_752
  · cases h; exact cover5_753
  · cases h; exact cover5_754
  · cases h; exact cover5_755
  · cases h; exact cover5_756
  · cases h; exact cover5_757
  · cases h; exact cover5_758
  · cases h; exact cover5_759
  · cases h; exact cover5_760
  · cases h; exact cover5_761
  · cases h; exact cover5_762
  · cases h; exact cover5_763
  · cases h; exact cover5_764
  · cases h; exact cover5_765
  · cases h; exact cover5_766
  · cases h; exact cover5_767

def cover5Block13 : List (Nat × Nat × Nat) := [
  (640, 279045, 2),
  (640, 262157, 2),
  (640, 16397, 2),
  (640, 286725, 2),
  (640, 270853, 2),
  (640, 25093, 2),
  (640, 287237, 2),
  (640, 8205, 2),
  (640, 278789, 2),
  (640, 262925, 2),
  (0, 262273, 0),
  (0, 16521, 0),
  (256, 262785, 1),
  (256, 278665, 1),
  (512, 278657, 2),
  (512, 641, 2),
  (512, 262281, 2),
  (512, 17033, 2),
  (0, 287113, 0),
  (0, 9097, 0),
  (256, 9089, 1),
  (256, 287617, 1),
  (256, 270729, 1),
  (256, 24969, 1),
  (512, 287105, 2),
  (512, 8585, 2),
  (0, 8325, 0),
  (0, 287365, 0),
  (0, 286861, 0),
  (0, 270989, 0),
  (0, 25229, 0),
  (0, 287373, 0),
  (256, 286853, 1),
  (256, 270981, 1),
  (256, 25221, 1),
  (256, 270477, 1),
  (256, 24717, 1),
  (256, 8845, 1),
  (512, 8325, 2),
  (512, 270469, 2),
  (512, 24709, 2),
  (512, 8837, 2),
  (512, 8333, 2),
  (512, 287373, 2),
  (0, 17285, 0),
  (0, 278925, 0),
  (256, 278917, 1),
  (256, 901, 1),
  (256, 16781, 1),
  (256, 263053, 1),
  (512, 16773, 2),
  (512, 262541, 2),
  (0, 24973, 0),
  (0, 287117, 0),
  (0, 25485, 0),
  (256, 24965, 1),
  (256, 8589, 1),
  (256, 24973, 1),
  (512, 8581, 2),
  (512, 271237, 2),
  (512, 287629, 2),
  (320, 287361, 1),
  (320, 8329, 1),
  (320, 270473, 1)
]

theorem cover5Block13_ok : ∀ labs bits prev,
    (labs, bits, prev) ∈ cover5Block13 →
    coverUntil 7 keys7 3 5 labs bits prev = true := by
  intro labs bits prev h
  simp only [cover5Block13, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · cases h; exact cover5_768
  · cases h; exact cover5_769
  · cases h; exact cover5_770
  · cases h; exact cover5_771
  · cases h; exact cover5_772
  · cases h; exact cover5_773
  · cases h; exact cover5_774
  · cases h; exact cover5_775
  · cases h; exact cover5_776
  · cases h; exact cover5_777
  · cases h; exact cover5_778
  · cases h; exact cover5_779
  · cases h; exact cover5_780
  · cases h; exact cover5_781
  · cases h; exact cover5_782
  · cases h; exact cover5_783
  · cases h; exact cover5_784
  · cases h; exact cover5_785
  · cases h; exact cover5_786
  · cases h; exact cover5_787
  · cases h; exact cover5_788
  · cases h; exact cover5_789
  · cases h; exact cover5_790
  · cases h; exact cover5_791
  · cases h; exact cover5_792
  · cases h; exact cover5_793
  · cases h; exact cover5_794
  · cases h; exact cover5_795
  · cases h; exact cover5_796
  · cases h; exact cover5_797
  · cases h; exact cover5_798
  · cases h; exact cover5_799
  · cases h; exact cover5_800
  · cases h; exact cover5_801
  · cases h; exact cover5_802
  · cases h; exact cover5_803
  · cases h; exact cover5_804
  · cases h; exact cover5_805
  · cases h; exact cover5_806
  · cases h; exact cover5_807
  · cases h; exact cover5_808
  · cases h; exact cover5_809
  · cases h; exact cover5_810
  · cases h; exact cover5_811
  · cases h; exact cover5_812
  · cases h; exact cover5_813
  · cases h; exact cover5_814
  · cases h; exact cover5_815
  · cases h; exact cover5_816
  · cases h; exact cover5_817
  · cases h; exact cover5_818
  · cases h; exact cover5_819
  · cases h; exact cover5_820
  · cases h; exact cover5_821
  · cases h; exact cover5_822
  · cases h; exact cover5_823
  · cases h; exact cover5_824
  · cases h; exact cover5_825
  · cases h; exact cover5_826
  · cases h; exact cover5_827
  · cases h; exact cover5_828
  · cases h; exact cover5_829
  · cases h; exact cover5_830
  · cases h; exact cover5_831

def cover5Block14 : List (Nat × Nat × Nat) := [
  (320, 24713, 1),
  (320, 8841, 1),
  (576, 8321, 2),
  (576, 8329, 2),
  (576, 287369, 2),
  (320, 897, 1),
  (320, 16777, 1),
  (576, 263041, 2),
  (576, 17289, 2),
  (320, 287105, 1),
  (320, 25473, 1),
  (320, 8585, 1),
  (320, 271241, 1),
  (576, 24961, 2),
  (576, 271233, 2),
  (320, 16517, 1),
  (320, 278661, 1),
  (320, 17029, 1),
  (320, 16525, 1),
  (320, 262797, 1),
  (576, 133, 2),
  (576, 16517, 2),
  (576, 279181, 2),
  (320, 24709, 1),
  (320, 8837, 1),
  (320, 8333, 1),
  (576, 8325, 2),
  (576, 25229, 2),
  (576, 287373, 2),
  (320, 16773, 1),
  (320, 279429, 1),
  (320, 262541, 1),
  (320, 909, 1),
  (576, 263045, 2),
  (576, 397, 2),
  (640, 129, 2),
  (640, 262785, 2),
  (640, 279177, 2),
  (640, 270473, 2),
  (640, 25225, 2),
  (640, 262529, 2),
  (640, 897, 2),
  (640, 263041, 2),
  (640, 278661, 2),
  (640, 17037, 2),
  (640, 270725, 2),
  (640, 24965, 2),
  (640, 8589, 2),
  (0, 262147, 0),
  (0, 16899, 0),
  (256, 279043, 1),
  (256, 262155, 1),
  (512, 278531, 2),
  (512, 262659, 2),
  (512, 11, 2),
  (512, 16907, 2),
  (0, 8451, 0),
  (0, 287491, 0),
  (0, 286987, 0),
  (0, 271115, 0),
  (0, 25355, 0),
  (0, 287499, 0),
  (256, 286979, 1),
  (256, 271107, 1)
]

theorem cover5Block14_ok : ∀ labs bits prev,
    (labs, bits, prev) ∈ cover5Block14 →
    coverUntil 7 keys7 3 5 labs bits prev = true := by
  intro labs bits prev h
  simp only [cover5Block14, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · cases h; exact cover5_832
  · cases h; exact cover5_833
  · cases h; exact cover5_834
  · cases h; exact cover5_835
  · cases h; exact cover5_836
  · cases h; exact cover5_837
  · cases h; exact cover5_838
  · cases h; exact cover5_839
  · cases h; exact cover5_840
  · cases h; exact cover5_841
  · cases h; exact cover5_842
  · cases h; exact cover5_843
  · cases h; exact cover5_844
  · cases h; exact cover5_845
  · cases h; exact cover5_846
  · cases h; exact cover5_847
  · cases h; exact cover5_848
  · cases h; exact cover5_849
  · cases h; exact cover5_850
  · cases h; exact cover5_851
  · cases h; exact cover5_852
  · cases h; exact cover5_853
  · cases h; exact cover5_854
  · cases h; exact cover5_855
  · cases h; exact cover5_856
  · cases h; exact cover5_857
  · cases h; exact cover5_858
  · cases h; exact cover5_859
  · cases h; exact cover5_860
  · cases h; exact cover5_861
  · cases h; exact cover5_862
  · cases h; exact cover5_863
  · cases h; exact cover5_864
  · cases h; exact cover5_865
  · cases h; exact cover5_866
  · cases h; exact cover5_867
  · cases h; exact cover5_868
  · cases h; exact cover5_869
  · cases h; exact cover5_870
  · cases h; exact cover5_871
  · cases h; exact cover5_872
  · cases h; exact cover5_873
  · cases h; exact cover5_874
  · cases h; exact cover5_875
  · cases h; exact cover5_876
  · cases h; exact cover5_877
  · cases h; exact cover5_878
  · cases h; exact cover5_879
  · cases h; exact cover5_880
  · cases h; exact cover5_881
  · cases h; exact cover5_882
  · cases h; exact cover5_883
  · cases h; exact cover5_884
  · cases h; exact cover5_885
  · cases h; exact cover5_886
  · cases h; exact cover5_887
  · cases h; exact cover5_888
  · cases h; exact cover5_889
  · cases h; exact cover5_890
  · cases h; exact cover5_891
  · cases h; exact cover5_892
  · cases h; exact cover5_893
  · cases h; exact cover5_894
  · cases h; exact cover5_895

def cover5Block15 : List (Nat × Nat × Nat) := [
  (256, 25347, 1),
  (256, 270603, 1),
  (256, 24843, 1),
  (256, 8971, 1),
  (512, 8451, 2),
  (512, 270595, 2),
  (512, 24835, 2),
  (512, 8963, 2),
  (512, 8459, 2),
  (512, 287499, 2),
  (0, 287239, 0),
  (0, 8719, 0),
  (256, 270855, 1),
  (256, 25095, 1),
  (256, 8207, 1),
  (256, 286735, 1),
  (512, 286727, 2),
  (512, 8711, 2),
  (0, 279303, 0),
  (0, 16655, 0),
  (256, 278791, 1),
  (256, 17159, 1),
  (256, 271, 1),
  (256, 262927, 1),
  (512, 16647, 2),
  (512, 262919, 2),
  (0, 25351, 0),
  (0, 287495, 0),
  (0, 25359, 0),
  (256, 24839, 1),
  (256, 8967, 1),
  (256, 25351, 1),
  (512, 8455, 2),
  (512, 270607, 2),
  (512, 287503, 2),
  (320, 8707, 1),
  (320, 270851, 1),
  (320, 25091, 1),
  (320, 286731, 1),
  (320, 8715, 1),
  (576, 8195, 2),
  (576, 8707, 2),
  (576, 287243, 2),
  (320, 16643, 1),
  (320, 278787, 1),
  (320, 17155, 1),
  (320, 16651, 1),
  (320, 262923, 1),
  (576, 259, 2),
  (576, 16643, 2),
  (576, 279307, 2),
  (320, 24835, 1),
  (320, 8963, 1),
  (320, 8459, 1),
  (576, 8451, 2),
  (576, 25355, 2),
  (576, 287499, 2),
  (320, 16903, 1),
  (320, 15, 1),
  (576, 262159, 2),
  (576, 16911, 2),
  (320, 286727, 1),
  (320, 8711, 1),
  (320, 24591, 1)
]

theorem cover5Block15_ok : ∀ labs bits prev,
    (labs, bits, prev) ∈ cover5Block15 →
    coverUntil 7 keys7 3 5 labs bits prev = true := by
  intro labs bits prev h
  simp only [cover5Block15, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · cases h; exact cover5_896
  · cases h; exact cover5_897
  · cases h; exact cover5_898
  · cases h; exact cover5_899
  · cases h; exact cover5_900
  · cases h; exact cover5_901
  · cases h; exact cover5_902
  · cases h; exact cover5_903
  · cases h; exact cover5_904
  · cases h; exact cover5_905
  · cases h; exact cover5_906
  · cases h; exact cover5_907
  · cases h; exact cover5_908
  · cases h; exact cover5_909
  · cases h; exact cover5_910
  · cases h; exact cover5_911
  · cases h; exact cover5_912
  · cases h; exact cover5_913
  · cases h; exact cover5_914
  · cases h; exact cover5_915
  · cases h; exact cover5_916
  · cases h; exact cover5_917
  · cases h; exact cover5_918
  · cases h; exact cover5_919
  · cases h; exact cover5_920
  · cases h; exact cover5_921
  · cases h; exact cover5_922
  · cases h; exact cover5_923
  · cases h; exact cover5_924
  · cases h; exact cover5_925
  · cases h; exact cover5_926
  · cases h; exact cover5_927
  · cases h; exact cover5_928
  · cases h; exact cover5_929
  · cases h; exact cover5_930
  · cases h; exact cover5_931
  · cases h; exact cover5_932
  · cases h; exact cover5_933
  · cases h; exact cover5_934
  · cases h; exact cover5_935
  · cases h; exact cover5_936
  · cases h; exact cover5_937
  · cases h; exact cover5_938
  · cases h; exact cover5_939
  · cases h; exact cover5_940
  · cases h; exact cover5_941
  · cases h; exact cover5_942
  · cases h; exact cover5_943
  · cases h; exact cover5_944
  · cases h; exact cover5_945
  · cases h; exact cover5_946
  · cases h; exact cover5_947
  · cases h; exact cover5_948
  · cases h; exact cover5_949
  · cases h; exact cover5_950
  · cases h; exact cover5_951
  · cases h; exact cover5_952
  · cases h; exact cover5_953
  · cases h; exact cover5_954
  · cases h; exact cover5_955
  · cases h; exact cover5_956
  · cases h; exact cover5_957
  · cases h; exact cover5_958
  · cases h; exact cover5_959

def cover5Block16 : List (Nat × Nat × Nat) := [
  (320, 270863, 1),
  (576, 24583, 2),
  (576, 270351, 2),
  (320, 16647, 1),
  (320, 262919, 1),
  (320, 278799, 1),
  (320, 783, 1),
  (576, 775, 2),
  (576, 262415, 2),
  (640, 3, 2),
  (640, 262155, 2),
  (640, 279051, 2),
  (640, 270851, 2),
  (640, 25099, 2),
  (640, 278787, 2),
  (640, 17163, 2),
  (640, 262151, 2),
  (640, 15, 2),
  (640, 262159, 2),
  (640, 270599, 2),
  (640, 24839, 2),
  (640, 8967, 2),
  (0, 286851, 0),
  (0, 270987, 0),
  (256, 24707, 1),
  (256, 270979, 1),
  (256, 270475, 1),
  (256, 25227, 1),
  (512, 270467, 2),
  (512, 8843, 2),
  (0, 263043, 0),
  (0, 278923, 0),
  (256, 278915, 1),
  (256, 899, 1),
  (256, 262539, 1),
  (256, 17291, 1),
  (512, 262531, 2),
  (512, 16779, 2),
  (0, 270731, 0),
  (0, 287115, 0),
  (0, 271243, 0),
  (256, 270723, 1),
  (256, 8587, 1),
  (256, 270731, 1),
  (512, 8579, 2),
  (512, 25475, 2),
  (512, 287627, 2),
  (0, 279175, 0),
  (0, 262287, 0),
  (256, 278663, 1),
  (256, 262791, 1),
  (256, 143, 1),
  (256, 17039, 1),
  (512, 262279, 2),
  (512, 17031, 2),
  (0, 270983, 0),
  (0, 287367, 0),
  (0, 270991, 0),
  (256, 270471, 1),
  (256, 8839, 1),
  (256, 270983, 1),
  (512, 8327, 2),
  (512, 24719, 2),
  (512, 287375, 2)
]

theorem cover5Block16_ok : ∀ labs bits prev,
    (labs, bits, prev) ∈ cover5Block16 →
    coverUntil 7 keys7 3 5 labs bits prev = true := by
  intro labs bits prev h
  simp only [cover5Block16, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · cases h; exact cover5_960
  · cases h; exact cover5_961
  · cases h; exact cover5_962
  · cases h; exact cover5_963
  · cases h; exact cover5_964
  · cases h; exact cover5_965
  · cases h; exact cover5_966
  · cases h; exact cover5_967
  · cases h; exact cover5_968
  · cases h; exact cover5_969
  · cases h; exact cover5_970
  · cases h; exact cover5_971
  · cases h; exact cover5_972
  · cases h; exact cover5_973
  · cases h; exact cover5_974
  · cases h; exact cover5_975
  · cases h; exact cover5_976
  · cases h; exact cover5_977
  · cases h; exact cover5_978
  · cases h; exact cover5_979
  · cases h; exact cover5_980
  · cases h; exact cover5_981
  · cases h; exact cover5_982
  · cases h; exact cover5_983
  · cases h; exact cover5_984
  · cases h; exact cover5_985
  · cases h; exact cover5_986
  · cases h; exact cover5_987
  · cases h; exact cover5_988
  · cases h; exact cover5_989
  · cases h; exact cover5_990
  · cases h; exact cover5_991
  · cases h; exact cover5_992
  · cases h; exact cover5_993
  · cases h; exact cover5_994
  · cases h; exact cover5_995
  · cases h; exact cover5_996
  · cases h; exact cover5_997
  · cases h; exact cover5_998
  · cases h; exact cover5_999
  · cases h; exact cover5_1000
  · cases h; exact cover5_1001
  · cases h; exact cover5_1002
  · cases h; exact cover5_1003
  · cases h; exact cover5_1004
  · cases h; exact cover5_1005
  · cases h; exact cover5_1006
  · cases h; exact cover5_1007
  · cases h; exact cover5_1008
  · cases h; exact cover5_1009
  · cases h; exact cover5_1010
  · cases h; exact cover5_1011
  · cases h; exact cover5_1012
  · cases h; exact cover5_1013
  · cases h; exact cover5_1014
  · cases h; exact cover5_1015
  · cases h; exact cover5_1016
  · cases h; exact cover5_1017
  · cases h; exact cover5_1018
  · cases h; exact cover5_1019
  · cases h; exact cover5_1020
  · cases h; exact cover5_1021
  · cases h; exact cover5_1022
  · cases h; exact cover5_1023

def cover5Block17 : List (Nat × Nat × Nat) := [
  (0, 278919, 0),
  (0, 279431, 0),
  (0, 278927, 0),
  (256, 262535, 1),
  (256, 16775, 1),
  (256, 278919, 1),
  (512, 391, 2),
  (512, 911, 2),
  (512, 279439, 2),
  (320, 262275, 1),
  (320, 278659, 1),
  (320, 262787, 1),
  (320, 262283, 1),
  (320, 17035, 1),
  (576, 131, 2),
  (576, 262275, 2),
  (576, 279179, 2),
  (320, 270467, 1),
  (320, 8835, 1),
  (320, 8331, 1),
  (576, 8323, 2),
  (576, 270987, 2),
  (576, 287371, 2),
  (320, 262531, 1),
  (320, 16771, 1),
  (320, 395, 1),
  (576, 387, 2),
  (576, 278923, 2),
  (576, 279435, 2),
  (320, 262279, 1),
  (320, 16519, 1),
  (320, 647, 1),
  (576, 135, 2),
  (576, 279175, 2),
  (576, 279183, 2),
  (320, 8583, 1),
  (320, 25487, 1),
  (320, 287631, 1),
  (576, 270727, 2),
  (576, 25479, 2),
  (576, 24975, 2),
  (576, 9103, 2),
  (576, 25487, 2),
  (640, 131, 2),
  (640, 279171, 2),
  (640, 278667, 2),
  (640, 262795, 2),
  (640, 17035, 2),
  (640, 279179, 2),
  (640, 270723, 2),
  (640, 287619, 2),
  (640, 24971, 2),
  (640, 9099, 2),
  (640, 270471, 2),
  (640, 25223, 2),
  (640, 286863, 2),
  (640, 8847, 2),
  (640, 262535, 2),
  (640, 17287, 2),
  (640, 16783, 2),
  (640, 263055, 2),
  (640, 8583, 2),
  (640, 270727, 2),
  (640, 287631, 2)
]

theorem cover5Block17_ok : ∀ labs bits prev,
    (labs, bits, prev) ∈ cover5Block17 →
    coverUntil 7 keys7 3 5 labs bits prev = true := by
  intro labs bits prev h
  simp only [cover5Block17, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · cases h; exact cover5_1024
  · cases h; exact cover5_1025
  · cases h; exact cover5_1026
  · cases h; exact cover5_1027
  · cases h; exact cover5_1028
  · cases h; exact cover5_1029
  · cases h; exact cover5_1030
  · cases h; exact cover5_1031
  · cases h; exact cover5_1032
  · cases h; exact cover5_1033
  · cases h; exact cover5_1034
  · cases h; exact cover5_1035
  · cases h; exact cover5_1036
  · cases h; exact cover5_1037
  · cases h; exact cover5_1038
  · cases h; exact cover5_1039
  · cases h; exact cover5_1040
  · cases h; exact cover5_1041
  · cases h; exact cover5_1042
  · cases h; exact cover5_1043
  · cases h; exact cover5_1044
  · cases h; exact cover5_1045
  · cases h; exact cover5_1046
  · cases h; exact cover5_1047
  · cases h; exact cover5_1048
  · cases h; exact cover5_1049
  · cases h; exact cover5_1050
  · cases h; exact cover5_1051
  · cases h; exact cover5_1052
  · cases h; exact cover5_1053
  · cases h; exact cover5_1054
  · cases h; exact cover5_1055
  · cases h; exact cover5_1056
  · cases h; exact cover5_1057
  · cases h; exact cover5_1058
  · cases h; exact cover5_1059
  · cases h; exact cover5_1060
  · cases h; exact cover5_1061
  · cases h; exact cover5_1062
  · cases h; exact cover5_1063
  · cases h; exact cover5_1064
  · cases h; exact cover5_1065
  · cases h; exact cover5_1066
  · cases h; exact cover5_1067
  · cases h; exact cover5_1068
  · cases h; exact cover5_1069
  · cases h; exact cover5_1070
  · cases h; exact cover5_1071
  · cases h; exact cover5_1072
  · cases h; exact cover5_1073
  · cases h; exact cover5_1074
  · cases h; exact cover5_1075
  · cases h; exact cover5_1076
  · cases h; exact cover5_1077
  · cases h; exact cover5_1078
  · cases h; exact cover5_1079
  · cases h; exact cover5_1080
  · cases h; exact cover5_1081
  · cases h; exact cover5_1082
  · cases h; exact cover5_1083
  · cases h; exact cover5_1084
  · cases h; exact cover5_1085
  · cases h; exact cover5_1086
  · cases h; exact cover5_1087

def cover5Block18 : List (Nat × Nat × Nat) := [
  (336, 8705, 1),
  (336, 8201, 1),
  (336, 8713, 1),
  (592, 8193, 2),
  (592, 286721, 2),
  (592, 287241, 2),
  (336, 16641, 1),
  (336, 265, 1),
  (336, 16649, 1),
  (592, 257, 2),
  (592, 262913, 2),
  (592, 279305, 2),
  (336, 25345, 1),
  (336, 8457, 1),
  (592, 270601, 2),
  (592, 25353, 2),
  (336, 16389, 1),
  (336, 517, 1),
  (336, 16901, 1),
  (592, 5, 2),
  (592, 262157, 2),
  (592, 279053, 2),
  (336, 8709, 1),
  (336, 24589, 1),
  (592, 270853, 2),
  (592, 25101, 2),
  (336, 16645, 1),
  (336, 781, 1),
  (592, 278789, 2),
  (592, 17165, 2),
  (656, 1, 2),
  (656, 16905, 2),
  (656, 279049, 2),
  (656, 24577, 2),
  (656, 270849, 2),
  (656, 270345, 2),
  (656, 25097, 2),
  (656, 278785, 2),
  (656, 769, 2),
  (656, 262409, 2),
  (656, 17161, 2),
  (656, 278533, 2),
  (656, 262661, 2),
  (656, 13, 2),
  (656, 16909, 2),
  (656, 8453, 2),
  (656, 270597, 2),
  (656, 24837, 2),
  (656, 8965, 2),
  (656, 8461, 2),
  (656, 287501, 2),
  (336, 262273, 1),
  (336, 137, 1),
  (336, 262281, 1),
  (592, 129, 2),
  (592, 17025, 2),
  (592, 279177, 2),
  (336, 270977, 1),
  (336, 8329, 1),
  (592, 24713, 2),
  (592, 270985, 2),
  (336, 278913, 1),
  (336, 393, 1),
  (592, 278921, 2)
]

theorem cover5Block18_ok : ∀ labs bits prev,
    (labs, bits, prev) ∈ cover5Block18 →
    coverUntil 7 keys7 3 5 labs bits prev = true := by
  intro labs bits prev h
  simp only [cover5Block18, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · cases h; exact cover5_1088
  · cases h; exact cover5_1089
  · cases h; exact cover5_1090
  · cases h; exact cover5_1091
  · cases h; exact cover5_1092
  · cases h; exact cover5_1093
  · cases h; exact cover5_1094
  · cases h; exact cover5_1095
  · cases h; exact cover5_1096
  · cases h; exact cover5_1097
  · cases h; exact cover5_1098
  · cases h; exact cover5_1099
  · cases h; exact cover5_1100
  · cases h; exact cover5_1101
  · cases h; exact cover5_1102
  · cases h; exact cover5_1103
  · cases h; exact cover5_1104
  · cases h; exact cover5_1105
  · cases h; exact cover5_1106
  · cases h; exact cover5_1107
  · cases h; exact cover5_1108
  · cases h; exact cover5_1109
  · cases h; exact cover5_1110
  · cases h; exact cover5_1111
  · cases h; exact cover5_1112
  · cases h; exact cover5_1113
  · cases h; exact cover5_1114
  · cases h; exact cover5_1115
  · cases h; exact cover5_1116
  · cases h; exact cover5_1117
  · cases h; exact cover5_1118
  · cases h; exact cover5_1119
  · cases h; exact cover5_1120
  · cases h; exact cover5_1121
  · cases h; exact cover5_1122
  · cases h; exact cover5_1123
  · cases h; exact cover5_1124
  · cases h; exact cover5_1125
  · cases h; exact cover5_1126
  · cases h; exact cover5_1127
  · cases h; exact cover5_1128
  · cases h; exact cover5_1129
  · cases h; exact cover5_1130
  · cases h; exact cover5_1131
  · cases h; exact cover5_1132
  · cases h; exact cover5_1133
  · cases h; exact cover5_1134
  · cases h; exact cover5_1135
  · cases h; exact cover5_1136
  · cases h; exact cover5_1137
  · cases h; exact cover5_1138
  · cases h; exact cover5_1139
  · cases h; exact cover5_1140
  · cases h; exact cover5_1141
  · cases h; exact cover5_1142
  · cases h; exact cover5_1143
  · cases h; exact cover5_1144
  · cases h; exact cover5_1145
  · cases h; exact cover5_1146
  · cases h; exact cover5_1147
  · cases h; exact cover5_1148
  · cases h; exact cover5_1149
  · cases h; exact cover5_1150
  · cases h; exact cover5_1151

def cover5Block19 : List (Nat × Nat × Nat) := [
  (592, 905, 2),
  (336, 133, 1),
  (336, 262277, 1),
  (336, 16517, 1),
  (336, 645, 1),
  (336, 141, 1),
  (336, 279181, 1),
  (592, 133, 2),
  (592, 279173, 2),
  (592, 278669, 2),
  (592, 262797, 2),
  (592, 17037, 2),
  (592, 279181, 2),
  (336, 270733, 1),
  (336, 25485, 1),
  (592, 270725, 2),
  (592, 287621, 2),
  (592, 24973, 2),
  (592, 9101, 2),
  (656, 278665, 2),
  (656, 262793, 2),
  (656, 17033, 2),
  (656, 25473, 2),
  (656, 287617, 2),
  (656, 25481, 2),
  (656, 270469, 2),
  (656, 8845, 2),
  (656, 262533, 2),
  (656, 16781, 2),
  (656, 8581, 2),
  (656, 25477, 2),
  (656, 287629, 2),
  (336, 262147, 1),
  (336, 515, 1),
  (336, 262659, 1),
  (592, 3, 2),
  (592, 16395, 2),
  (592, 279051, 2),
  (336, 8707, 1),
  (336, 270347, 1),
  (592, 25091, 2),
  (592, 270859, 2),
  (336, 259, 1),
  (336, 262403, 1),
  (336, 16643, 1),
  (336, 771, 1),
  (336, 267, 1),
  (336, 279307, 1),
  (592, 259, 2),
  (592, 279299, 2),
  (592, 278795, 2),
  (592, 262923, 2),
  (592, 17163, 2),
  (592, 279307, 2),
  (336, 278535, 1),
  (336, 519, 1),
  (592, 279047, 2),
  (592, 527, 2),
  (336, 271111, 1),
  (336, 25359, 1),
  (592, 270599, 2),
  (592, 25351, 2),
  (592, 286991, 2),
  (592, 8975, 2)
]

theorem cover5Block19_ok : ∀ labs bits prev,
    (labs, bits, prev) ∈ cover5Block19 →
    coverUntil 7 keys7 3 5 labs bits prev = true := by
  intro labs bits prev h
  simp only [cover5Block19, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · cases h; exact cover5_1152
  · cases h; exact cover5_1153
  · cases h; exact cover5_1154
  · cases h; exact cover5_1155
  · cases h; exact cover5_1156
  · cases h; exact cover5_1157
  · cases h; exact cover5_1158
  · cases h; exact cover5_1159
  · cases h; exact cover5_1160
  · cases h; exact cover5_1161
  · cases h; exact cover5_1162
  · cases h; exact cover5_1163
  · cases h; exact cover5_1164
  · cases h; exact cover5_1165
  · cases h; exact cover5_1166
  · cases h; exact cover5_1167
  · cases h; exact cover5_1168
  · cases h; exact cover5_1169
  · cases h; exact cover5_1170
  · cases h; exact cover5_1171
  · cases h; exact cover5_1172
  · cases h; exact cover5_1173
  · cases h; exact cover5_1174
  · cases h; exact cover5_1175
  · cases h; exact cover5_1176
  · cases h; exact cover5_1177
  · cases h; exact cover5_1178
  · cases h; exact cover5_1179
  · cases h; exact cover5_1180
  · cases h; exact cover5_1181
  · cases h; exact cover5_1182
  · cases h; exact cover5_1183
  · cases h; exact cover5_1184
  · cases h; exact cover5_1185
  · cases h; exact cover5_1186
  · cases h; exact cover5_1187
  · cases h; exact cover5_1188
  · cases h; exact cover5_1189
  · cases h; exact cover5_1190
  · cases h; exact cover5_1191
  · cases h; exact cover5_1192
  · cases h; exact cover5_1193
  · cases h; exact cover5_1194
  · cases h; exact cover5_1195
  · cases h; exact cover5_1196
  · cases h; exact cover5_1197
  · cases h; exact cover5_1198
  · cases h; exact cover5_1199
  · cases h; exact cover5_1200
  · cases h; exact cover5_1201
  · cases h; exact cover5_1202
  · cases h; exact cover5_1203
  · cases h; exact cover5_1204
  · cases h; exact cover5_1205
  · cases h; exact cover5_1206
  · cases h; exact cover5_1207
  · cases h; exact cover5_1208
  · cases h; exact cover5_1209
  · cases h; exact cover5_1210
  · cases h; exact cover5_1211
  · cases h; exact cover5_1212
  · cases h; exact cover5_1213
  · cases h; exact cover5_1214
  · cases h; exact cover5_1215

def cover5Block20 : List (Nat × Nat × Nat) := [
  (656, 279043, 2),
  (656, 262667, 2),
  (656, 16907, 2),
  (656, 270595, 2),
  (656, 8971, 2),
  (656, 24591, 2),
  (656, 286735, 2),
  (656, 25103, 2),
  (656, 262407, 2),
  (656, 17159, 2),
  (656, 8455, 2),
  (656, 24847, 2),
  (656, 287503, 2),
  (336, 262275, 1),
  (336, 651, 1),
  (592, 278659, 2),
  (592, 262795, 2),
  (336, 24971, 1),
  (336, 271243, 1),
  (592, 24963, 2),
  (592, 287619, 2),
  (592, 270731, 2),
  (592, 9099, 2),
  (336, 25223, 1),
  (336, 270991, 1),
  (592, 24711, 2),
  (592, 270983, 2),
  (592, 286863, 2),
  (592, 8847, 2),
  (336, 391, 1),
  (336, 279431, 1),
  (336, 278927, 1),
  (336, 263055, 1),
  (336, 17295, 1),
  (336, 279439, 1),
  (592, 278919, 2),
  (592, 263047, 2),
  (592, 17287, 2),
  (592, 262543, 2),
  (592, 16783, 2),
  (592, 911, 2),
  (336, 9103, 1),
  (336, 271247, 1),
  (336, 25487, 1),
  (592, 9095, 2),
  (592, 8591, 2),
  (592, 9103, 2),
  (656, 24707, 2),
  (656, 8843, 2),
  (656, 279427, 2),
  (656, 395, 2),
  (656, 262539, 2),
  (656, 16779, 2),
  (656, 907, 2),
  (656, 271235, 2),
  (656, 25475, 2),
  (656, 8587, 2),
  (656, 287115, 2),
  (656, 647, 2),
  (656, 262791, 2),
  (656, 17031, 2),
  (656, 278671, 2),
  (656, 655, 2),
  (656, 8839, 2)
]

theorem cover5Block20_ok : ∀ labs bits prev,
    (labs, bits, prev) ∈ cover5Block20 →
    coverUntil 7 keys7 3 5 labs bits prev = true := by
  intro labs bits prev h
  simp only [cover5Block20, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · cases h; exact cover5_1216
  · cases h; exact cover5_1217
  · cases h; exact cover5_1218
  · cases h; exact cover5_1219
  · cases h; exact cover5_1220
  · cases h; exact cover5_1221
  · cases h; exact cover5_1222
  · cases h; exact cover5_1223
  · cases h; exact cover5_1224
  · cases h; exact cover5_1225
  · cases h; exact cover5_1226
  · cases h; exact cover5_1227
  · cases h; exact cover5_1228
  · cases h; exact cover5_1229
  · cases h; exact cover5_1230
  · cases h; exact cover5_1231
  · cases h; exact cover5_1232
  · cases h; exact cover5_1233
  · cases h; exact cover5_1234
  · cases h; exact cover5_1235
  · cases h; exact cover5_1236
  · cases h; exact cover5_1237
  · cases h; exact cover5_1238
  · cases h; exact cover5_1239
  · cases h; exact cover5_1240
  · cases h; exact cover5_1241
  · cases h; exact cover5_1242
  · cases h; exact cover5_1243
  · cases h; exact cover5_1244
  · cases h; exact cover5_1245
  · cases h; exact cover5_1246
  · cases h; exact cover5_1247
  · cases h; exact cover5_1248
  · cases h; exact cover5_1249
  · cases h; exact cover5_1250
  · cases h; exact cover5_1251
  · cases h; exact cover5_1252
  · cases h; exact cover5_1253
  · cases h; exact cover5_1254
  · cases h; exact cover5_1255
  · cases h; exact cover5_1256
  · cases h; exact cover5_1257
  · cases h; exact cover5_1258
  · cases h; exact cover5_1259
  · cases h; exact cover5_1260
  · cases h; exact cover5_1261
  · cases h; exact cover5_1262
  · cases h; exact cover5_1263
  · cases h; exact cover5_1264
  · cases h; exact cover5_1265
  · cases h; exact cover5_1266
  · cases h; exact cover5_1267
  · cases h; exact cover5_1268
  · cases h; exact cover5_1269
  · cases h; exact cover5_1270
  · cases h; exact cover5_1271
  · cases h; exact cover5_1272
  · cases h; exact cover5_1273
  · cases h; exact cover5_1274
  · cases h; exact cover5_1275
  · cases h; exact cover5_1276
  · cases h; exact cover5_1277
  · cases h; exact cover5_1278
  · cases h; exact cover5_1279

def cover5Block21 : List (Nat × Nat × Nat) := [
  (656, 287367, 2),
  (656, 270479, 2),
  (656, 24719, 2),
  (656, 16775, 2),
  (656, 903, 2),
  (656, 399, 2),
  (672, 521, 2),
  (672, 262665, 2),
  (672, 16905, 2),
  (672, 25345, 2),
  (672, 286985, 2),
  (672, 287237, 2),
  (672, 24589, 2),
  (672, 261, 2),
  (672, 262405, 2),
  (672, 279309, 2),
  (672, 8453, 2),
  (672, 271117, 2),
  (672, 287501, 2),
  (672, 270977, 2),
  (672, 286857, 2),
  (672, 278913, 2),
  (672, 263041, 2),
  (672, 17281, 2),
  (672, 279425, 2),
  (672, 393, 2),
  (672, 9089, 2),
  (672, 271233, 2),
  (672, 25473, 2),
  (672, 287113, 2),
  (672, 9097, 2),
  (672, 645, 2),
  (672, 141, 2),
  (672, 653, 2),
  (672, 286853, 2),
  (672, 287365, 2),
  (672, 286861, 2),
  (672, 17285, 2),
  (672, 397, 2),
  (672, 287235, 2),
  (672, 270347, 2),
  (672, 771, 2),
  (672, 267, 2),
  (672, 779, 2),
  (672, 286979, 2),
  (672, 287491, 2),
  (672, 286987, 2),
  (672, 278535, 2),
  (672, 519, 2),
  (672, 262159, 2),
  (672, 16399, 2),
  (672, 278543, 2),
  (672, 287239, 2),
  (672, 8207, 2),
  (672, 270351, 2),
  (672, 24591, 2),
  (672, 8719, 2),
  (672, 775, 2),
  (672, 16655, 2),
  (672, 131, 2),
  (672, 16515, 2),
  (672, 279179, 2),
  (672, 8323, 2),
  (672, 25227, 2)
]

theorem cover5Block21_ok : ∀ labs bits prev,
    (labs, bits, prev) ∈ cover5Block21 →
    coverUntil 7 keys7 3 5 labs bits prev = true := by
  intro labs bits prev h
  simp only [cover5Block21, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · cases h; exact cover5_1280
  · cases h; exact cover5_1281
  · cases h; exact cover5_1282
  · cases h; exact cover5_1283
  · cases h; exact cover5_1284
  · cases h; exact cover5_1285
  · cases h; exact cover5_1286
  · cases h; exact cover5_1287
  · cases h; exact cover5_1288
  · cases h; exact cover5_1289
  · cases h; exact cover5_1290
  · cases h; exact cover5_1291
  · cases h; exact cover5_1292
  · cases h; exact cover5_1293
  · cases h; exact cover5_1294
  · cases h; exact cover5_1295
  · cases h; exact cover5_1296
  · cases h; exact cover5_1297
  · cases h; exact cover5_1298
  · cases h; exact cover5_1299
  · cases h; exact cover5_1300
  · cases h; exact cover5_1301
  · cases h; exact cover5_1302
  · cases h; exact cover5_1303
  · cases h; exact cover5_1304
  · cases h; exact cover5_1305
  · cases h; exact cover5_1306
  · cases h; exact cover5_1307
  · cases h; exact cover5_1308
  · cases h; exact cover5_1309
  · cases h; exact cover5_1310
  · cases h; exact cover5_1311
  · cases h; exact cover5_1312
  · cases h; exact cover5_1313
  · cases h; exact cover5_1314
  · cases h; exact cover5_1315
  · cases h; exact cover5_1316
  · cases h; exact cover5_1317
  · cases h; exact cover5_1318
  · cases h; exact cover5_1319
  · cases h; exact cover5_1320
  · cases h; exact cover5_1321
  · cases h; exact cover5_1322
  · cases h; exact cover5_1323
  · cases h; exact cover5_1324
  · cases h; exact cover5_1325
  · cases h; exact cover5_1326
  · cases h; exact cover5_1327
  · cases h; exact cover5_1328
  · cases h; exact cover5_1329
  · cases h; exact cover5_1330
  · cases h; exact cover5_1331
  · cases h; exact cover5_1332
  · cases h; exact cover5_1333
  · cases h; exact cover5_1334
  · cases h; exact cover5_1335
  · cases h; exact cover5_1336
  · cases h; exact cover5_1337
  · cases h; exact cover5_1338
  · cases h; exact cover5_1339
  · cases h; exact cover5_1340
  · cases h; exact cover5_1341
  · cases h; exact cover5_1342
  · cases h; exact cover5_1343

def cover5Block22 : List (Nat × Nat × Nat) := [
  (672, 287371, 2),
  (672, 263043, 2),
  (672, 395, 2),
  (672, 647, 2),
  (672, 262287, 2),
  (672, 270727, 2),
  (672, 24967, 2),
  (672, 287111, 2),
  (340, 270848, 1),
  (340, 25088, 1),
  (340, 8200, 1),
  (340, 286728, 1),
  (596, 286720, 2),
  (596, 8704, 2),
  (340, 278784, 1),
  (340, 17152, 1),
  (340, 264, 1),
  (340, 262920, 1),
  (596, 16640, 2),
  (596, 262912, 2),
  (340, 24832, 1),
  (340, 8960, 1),
  (340, 25344, 1),
  (596, 8448, 2),
  (596, 270600, 2),
  (596, 287496, 2),
  (340, 16388, 1),
  (340, 516, 1),
  (340, 12, 1),
  (596, 4, 2),
  (596, 16908, 2),
  (596, 279052, 2),
  (340, 286724, 1),
  (340, 270860, 1),
  (596, 24580, 2),
  (596, 270852, 2),
  (596, 270348, 2),
  (596, 25100, 2),
  (340, 262916, 1),
  (340, 278796, 1),
  (596, 278788, 2),
  (596, 772, 2),
  (596, 262412, 2),
  (596, 17164, 2),
  (660, 262152, 2),
  (660, 16904, 2),
  (660, 24576, 2),
  (660, 270344, 2),
  (660, 768, 2),
  (660, 262408, 2),
  (660, 262148, 2),
  (660, 278532, 2),
  (660, 262660, 2),
  (660, 262156, 2),
  (660, 16908, 2),
  (660, 8452, 2),
  (660, 8460, 2),
  (660, 287500, 2),
  (340, 278656, 1),
  (340, 262784, 1),
  (340, 136, 1),
  (340, 17032, 1),
  (596, 262272, 2),
  (596, 17024, 2)
]

theorem cover5Block22_ok : ∀ labs bits prev,
    (labs, bits, prev) ∈ cover5Block22 →
    coverUntil 7 keys7 3 5 labs bits prev = true := by
  intro labs bits prev h
  simp only [cover5Block22, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · cases h; exact cover5_1344
  · cases h; exact cover5_1345
  · cases h; exact cover5_1346
  · cases h; exact cover5_1347
  · cases h; exact cover5_1348
  · cases h; exact cover5_1349
  · cases h; exact cover5_1350
  · cases h; exact cover5_1351
  · cases h; exact cover5_1352
  · cases h; exact cover5_1353
  · cases h; exact cover5_1354
  · cases h; exact cover5_1355
  · cases h; exact cover5_1356
  · cases h; exact cover5_1357
  · cases h; exact cover5_1358
  · cases h; exact cover5_1359
  · cases h; exact cover5_1360
  · cases h; exact cover5_1361
  · cases h; exact cover5_1362
  · cases h; exact cover5_1363
  · cases h; exact cover5_1364
  · cases h; exact cover5_1365
  · cases h; exact cover5_1366
  · cases h; exact cover5_1367
  · cases h; exact cover5_1368
  · cases h; exact cover5_1369
  · cases h; exact cover5_1370
  · cases h; exact cover5_1371
  · cases h; exact cover5_1372
  · cases h; exact cover5_1373
  · cases h; exact cover5_1374
  · cases h; exact cover5_1375
  · cases h; exact cover5_1376
  · cases h; exact cover5_1377
  · cases h; exact cover5_1378
  · cases h; exact cover5_1379
  · cases h; exact cover5_1380
  · cases h; exact cover5_1381
  · cases h; exact cover5_1382
  · cases h; exact cover5_1383
  · cases h; exact cover5_1384
  · cases h; exact cover5_1385
  · cases h; exact cover5_1386
  · cases h; exact cover5_1387
  · cases h; exact cover5_1388
  · cases h; exact cover5_1389
  · cases h; exact cover5_1390
  · cases h; exact cover5_1391
  · cases h; exact cover5_1392
  · cases h; exact cover5_1393
  · cases h; exact cover5_1394
  · cases h; exact cover5_1395
  · cases h; exact cover5_1396
  · cases h; exact cover5_1397
  · cases h; exact cover5_1398
  · cases h; exact cover5_1399
  · cases h; exact cover5_1400
  · cases h; exact cover5_1401
  · cases h; exact cover5_1402
  · cases h; exact cover5_1403
  · cases h; exact cover5_1404
  · cases h; exact cover5_1405
  · cases h; exact cover5_1406
  · cases h; exact cover5_1407

def cover5Block23 : List (Nat × Nat × Nat) := [
  (340, 270464, 1),
  (340, 8832, 1),
  (340, 270976, 1),
  (596, 8320, 2),
  (596, 24712, 2),
  (596, 287368, 2),
  (340, 262528, 1),
  (340, 16768, 1),
  (340, 278912, 1),
  (596, 384, 2),
  (596, 904, 2),
  (596, 279432, 2),
  (340, 132, 1),
  (340, 140, 1),
  (340, 279180, 1),
  (596, 278668, 2),
  (596, 262796, 2),
  (596, 17036, 2),
  (340, 8580, 1),
  (340, 270732, 1),
  (340, 287628, 1),
  (596, 25476, 2),
  (596, 287620, 2),
  (596, 25484, 2),
  (660, 128, 2),
  (660, 279168, 2),
  (660, 279176, 2),
  (660, 270720, 2),
  (660, 25472, 2),
  (660, 24968, 2),
  (660, 9096, 2),
  (660, 25480, 2),
  (660, 25220, 2),
  (660, 286860, 2),
  (660, 17284, 2),
  (660, 263052, 2),
  (660, 270724, 2),
  (660, 25476, 2),
  (340, 262146, 1),
  (340, 514, 1),
  (340, 10, 1),
  (596, 2, 2),
  (596, 262666, 2),
  (596, 279050, 2),
  (340, 286722, 1),
  (340, 25098, 1),
  (596, 270338, 2),
  (596, 25090, 2),
  (596, 24586, 2),
  (596, 270858, 2),
  (340, 258, 1),
  (340, 266, 1),
  (340, 279306, 1),
  (596, 278794, 2),
  (596, 262922, 2),
  (596, 17162, 2),
  (340, 6, 1),
  (340, 518, 1),
  (340, 279054, 1),
  (596, 279046, 2),
  (596, 262670, 2),
  (596, 16910, 2),
  (340, 24838, 1),
  (340, 271110, 1)
]

theorem cover5Block23_ok : ∀ labs bits prev,
    (labs, bits, prev) ∈ cover5Block23 →
    coverUntil 7 keys7 3 5 labs bits prev = true := by
  intro labs bits prev h
  simp only [cover5Block23, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · cases h; exact cover5_1408
  · cases h; exact cover5_1409
  · cases h; exact cover5_1410
  · cases h; exact cover5_1411
  · cases h; exact cover5_1412
  · cases h; exact cover5_1413
  · cases h; exact cover5_1414
  · cases h; exact cover5_1415
  · cases h; exact cover5_1416
  · cases h; exact cover5_1417
  · cases h; exact cover5_1418
  · cases h; exact cover5_1419
  · cases h; exact cover5_1420
  · cases h; exact cover5_1421
  · cases h; exact cover5_1422
  · cases h; exact cover5_1423
  · cases h; exact cover5_1424
  · cases h; exact cover5_1425
  · cases h; exact cover5_1426
  · cases h; exact cover5_1427
  · cases h; exact cover5_1428
  · cases h; exact cover5_1429
  · cases h; exact cover5_1430
  · cases h; exact cover5_1431
  · cases h; exact cover5_1432
  · cases h; exact cover5_1433
  · cases h; exact cover5_1434
  · cases h; exact cover5_1435
  · cases h; exact cover5_1436
  · cases h; exact cover5_1437
  · cases h; exact cover5_1438
  · cases h; exact cover5_1439
  · cases h; exact cover5_1440
  · cases h; exact cover5_1441
  · cases h; exact cover5_1442
  · cases h; exact cover5_1443
  · cases h; exact cover5_1444
  · cases h; exact cover5_1445
  · cases h; exact cover5_1446
  · cases h; exact cover5_1447
  · cases h; exact cover5_1448
  · cases h; exact cover5_1449
  · cases h; exact cover5_1450
  · cases h; exact cover5_1451
  · cases h; exact cover5_1452
  · cases h; exact cover5_1453
  · cases h; exact cover5_1454
  · cases h; exact cover5_1455
  · cases h; exact cover5_1456
  · cases h; exact cover5_1457
  · cases h; exact cover5_1458
  · cases h; exact cover5_1459
  · cases h; exact cover5_1460
  · cases h; exact cover5_1461
  · cases h; exact cover5_1462
  · cases h; exact cover5_1463
  · cases h; exact cover5_1464
  · cases h; exact cover5_1465
  · cases h; exact cover5_1466
  · cases h; exact cover5_1467
  · cases h; exact cover5_1468
  · cases h; exact cover5_1469
  · cases h; exact cover5_1470
  · cases h; exact cover5_1471

def cover5Block24 : List (Nat × Nat × Nat) := [
  (340, 270606, 1),
  (340, 25358, 1),
  (596, 270598, 2),
  (596, 8974, 2),
  (660, 522, 2),
  (660, 262666, 2),
  (660, 16906, 2),
  (660, 25346, 2),
  (660, 286986, 2),
  (660, 287238, 2),
  (660, 24590, 2),
  (660, 262, 2),
  (660, 262406, 2),
  (660, 279310, 2),
  (660, 8454, 2),
  (660, 271118, 2),
  (660, 287502, 2),
  (340, 17026, 1),
  (340, 278666, 1),
  (596, 278658, 2),
  (596, 642, 2),
  (596, 16522, 2),
  (596, 262794, 2),
  (340, 8578, 1),
  (340, 24970, 1),
  (340, 287626, 1),
  (596, 271234, 2),
  (596, 287618, 2),
  (596, 271242, 2),
  (340, 270470, 1),
  (340, 25222, 1),
  (340, 24718, 1),
  (340, 270990, 1),
  (596, 24710, 2),
  (596, 8846, 2),
  (340, 278926, 1),
  (340, 263054, 1),
  (340, 17294, 1),
  (596, 279430, 2),
  (596, 398, 2),
  (596, 262542, 2),
  (596, 16782, 2),
  (596, 910, 2),
  (340, 287622, 1),
  (340, 9102, 1),
  (596, 271238, 2),
  (596, 25478, 2),
  (596, 8590, 2),
  (596, 287118, 2),
  (660, 270978, 2),
  (660, 286858, 2),
  (660, 278914, 2),
  (660, 263042, 2),
  (660, 17282, 2),
  (660, 279426, 2),
  (660, 394, 2),
  (660, 9090, 2),
  (660, 271234, 2),
  (660, 25474, 2),
  (660, 287114, 2),
  (660, 9098, 2),
  (660, 646, 2),
  (660, 142, 2),
  (660, 654, 2)
]

theorem cover5Block24_ok : ∀ labs bits prev,
    (labs, bits, prev) ∈ cover5Block24 →
    coverUntil 7 keys7 3 5 labs bits prev = true := by
  intro labs bits prev h
  simp only [cover5Block24, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · cases h; exact cover5_1472
  · cases h; exact cover5_1473
  · cases h; exact cover5_1474
  · cases h; exact cover5_1475
  · cases h; exact cover5_1476
  · cases h; exact cover5_1477
  · cases h; exact cover5_1478
  · cases h; exact cover5_1479
  · cases h; exact cover5_1480
  · cases h; exact cover5_1481
  · cases h; exact cover5_1482
  · cases h; exact cover5_1483
  · cases h; exact cover5_1484
  · cases h; exact cover5_1485
  · cases h; exact cover5_1486
  · cases h; exact cover5_1487
  · cases h; exact cover5_1488
  · cases h; exact cover5_1489
  · cases h; exact cover5_1490
  · cases h; exact cover5_1491
  · cases h; exact cover5_1492
  · cases h; exact cover5_1493
  · cases h; exact cover5_1494
  · cases h; exact cover5_1495
  · cases h; exact cover5_1496
  · cases h; exact cover5_1497
  · cases h; exact cover5_1498
  · cases h; exact cover5_1499
  · cases h; exact cover5_1500
  · cases h; exact cover5_1501
  · cases h; exact cover5_1502
  · cases h; exact cover5_1503
  · cases h; exact cover5_1504
  · cases h; exact cover5_1505
  · cases h; exact cover5_1506
  · cases h; exact cover5_1507
  · cases h; exact cover5_1508
  · cases h; exact cover5_1509
  · cases h; exact cover5_1510
  · cases h; exact cover5_1511
  · cases h; exact cover5_1512
  · cases h; exact cover5_1513
  · cases h; exact cover5_1514
  · cases h; exact cover5_1515
  · cases h; exact cover5_1516
  · cases h; exact cover5_1517
  · cases h; exact cover5_1518
  · cases h; exact cover5_1519
  · cases h; exact cover5_1520
  · cases h; exact cover5_1521
  · cases h; exact cover5_1522
  · cases h; exact cover5_1523
  · cases h; exact cover5_1524
  · cases h; exact cover5_1525
  · cases h; exact cover5_1526
  · cases h; exact cover5_1527
  · cases h; exact cover5_1528
  · cases h; exact cover5_1529
  · cases h; exact cover5_1530
  · cases h; exact cover5_1531
  · cases h; exact cover5_1532
  · cases h; exact cover5_1533
  · cases h; exact cover5_1534
  · cases h; exact cover5_1535

def cover5Block25 : List (Nat × Nat × Nat) := [
  (660, 286854, 2),
  (660, 287366, 2),
  (660, 286862, 2),
  (660, 17286, 2),
  (660, 398, 2),
  (676, 279040, 2),
  (676, 520, 2),
  (676, 270592, 2),
  (676, 25344, 2),
  (676, 286984, 2),
  (676, 8968, 2),
  (676, 287236, 2),
  (676, 286732, 2),
  (676, 25100, 2),
  (676, 260, 2),
  (676, 17156, 2),
  (676, 279308, 2),
  (676, 24844, 2),
  (676, 271116, 2),
  (676, 24704, 2),
  (676, 270976, 2),
  (676, 286856, 2),
  (676, 8840, 2),
  (676, 278912, 2),
  (676, 263040, 2),
  (676, 17280, 2),
  (676, 262536, 2),
  (676, 16776, 2),
  (676, 904, 2),
  (676, 9088, 2),
  (676, 8584, 2),
  (676, 9096, 2),
  (676, 262788, 2),
  (676, 17028, 2),
  (676, 140, 2),
  (676, 278668, 2),
  (676, 286852, 2),
  (676, 8836, 2),
  (676, 270476, 2),
  (676, 24716, 2),
  (676, 286860, 2),
  (676, 16772, 2),
  (676, 900, 2),
  (676, 17284, 2),
  (676, 287234, 2),
  (676, 286730, 2),
  (676, 270858, 2),
  (676, 262914, 2),
  (676, 17154, 2),
  (676, 266, 2),
  (676, 278794, 2),
  (676, 286978, 2),
  (676, 8962, 2),
  (676, 270602, 2),
  (676, 24842, 2),
  (676, 286986, 2),
  (676, 518, 2),
  (676, 279046, 2),
  (676, 262158, 2),
  (676, 16398, 2),
  (676, 286726, 2),
  (676, 270854, 2),
  (676, 25094, 2),
  (676, 287238, 2)
]

theorem cover5Block25_ok : ∀ labs bits prev,
    (labs, bits, prev) ∈ cover5Block25 →
    coverUntil 7 keys7 3 5 labs bits prev = true := by
  intro labs bits prev h
  simp only [cover5Block25, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · cases h; exact cover5_1536
  · cases h; exact cover5_1537
  · cases h; exact cover5_1538
  · cases h; exact cover5_1539
  · cases h; exact cover5_1540
  · cases h; exact cover5_1541
  · cases h; exact cover5_1542
  · cases h; exact cover5_1543
  · cases h; exact cover5_1544
  · cases h; exact cover5_1545
  · cases h; exact cover5_1546
  · cases h; exact cover5_1547
  · cases h; exact cover5_1548
  · cases h; exact cover5_1549
  · cases h; exact cover5_1550
  · cases h; exact cover5_1551
  · cases h; exact cover5_1552
  · cases h; exact cover5_1553
  · cases h; exact cover5_1554
  · cases h; exact cover5_1555
  · cases h; exact cover5_1556
  · cases h; exact cover5_1557
  · cases h; exact cover5_1558
  · cases h; exact cover5_1559
  · cases h; exact cover5_1560
  · cases h; exact cover5_1561
  · cases h; exact cover5_1562
  · cases h; exact cover5_1563
  · cases h; exact cover5_1564
  · cases h; exact cover5_1565
  · cases h; exact cover5_1566
  · cases h; exact cover5_1567
  · cases h; exact cover5_1568
  · cases h; exact cover5_1569
  · cases h; exact cover5_1570
  · cases h; exact cover5_1571
  · cases h; exact cover5_1572
  · cases h; exact cover5_1573
  · cases h; exact cover5_1574
  · cases h; exact cover5_1575
  · cases h; exact cover5_1576
  · cases h; exact cover5_1577
  · cases h; exact cover5_1578
  · cases h; exact cover5_1579
  · cases h; exact cover5_1580
  · cases h; exact cover5_1581
  · cases h; exact cover5_1582
  · cases h; exact cover5_1583
  · cases h; exact cover5_1584
  · cases h; exact cover5_1585
  · cases h; exact cover5_1586
  · cases h; exact cover5_1587
  · cases h; exact cover5_1588
  · cases h; exact cover5_1589
  · cases h; exact cover5_1590
  · cases h; exact cover5_1591
  · cases h; exact cover5_1592
  · cases h; exact cover5_1593
  · cases h; exact cover5_1594
  · cases h; exact cover5_1595
  · cases h; exact cover5_1596
  · cases h; exact cover5_1597
  · cases h; exact cover5_1598
  · cases h; exact cover5_1599

def cover5Block26 : List (Nat × Nat × Nat) := [
  (676, 8206, 2),
  (676, 278790, 2),
  (676, 262926, 2),
  (676, 130, 2),
  (676, 262786, 2),
  (676, 279178, 2),
  (676, 270474, 2),
  (676, 25226, 2),
  (676, 262530, 2),
  (676, 898, 2),
  (676, 263042, 2),
  (676, 278662, 2),
  (676, 17038, 2),
  (676, 270726, 2),
  (676, 24966, 2),
  (676, 8590, 2),
  (340, 262145, 1),
  (340, 16385, 1),
  (340, 9, 1),
  (596, 1, 2),
  (596, 278537, 2),
  (596, 279049, 2),
  (340, 8193, 1),
  (340, 8201, 1),
  (340, 287241, 1),
  (596, 286729, 2),
  (596, 270857, 2),
  (596, 25097, 2),
  (340, 262913, 1),
  (340, 17161, 1),
  (596, 262401, 2),
  (596, 17153, 2),
  (596, 278793, 2),
  (596, 777, 2),
  (340, 5, 1),
  (340, 16389, 1),
  (340, 279053, 1),
  (596, 279045, 2),
  (596, 278541, 2),
  (596, 16909, 2),
  (340, 286981, 1),
  (340, 8965, 1),
  (340, 270605, 1),
  (340, 25357, 1),
  (596, 270597, 2),
  (596, 24845, 2),
  (660, 16393, 2),
  (660, 278537, 2),
  (660, 16905, 2),
  (660, 25345, 2),
  (660, 271113, 2),
  (660, 8197, 2),
  (660, 270341, 2),
  (660, 287245, 2),
  (660, 279301, 2),
  (660, 781, 2),
  (660, 8453, 2),
  (660, 286989, 2),
  (660, 287501, 2),
  (340, 17025, 1),
  (340, 262793, 1),
  (596, 16513, 2),
  (596, 262785, 2),
  (596, 278665, 2)
]

theorem cover5Block26_ok : ∀ labs bits prev,
    (labs, bits, prev) ∈ cover5Block26 →
    coverUntil 7 keys7 3 5 labs bits prev = true := by
  intro labs bits prev h
  simp only [cover5Block26, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · cases h; exact cover5_1600
  · cases h; exact cover5_1601
  · cases h; exact cover5_1602
  · cases h; exact cover5_1603
  · cases h; exact cover5_1604
  · cases h; exact cover5_1605
  · cases h; exact cover5_1606
  · cases h; exact cover5_1607
  · cases h; exact cover5_1608
  · cases h; exact cover5_1609
  · cases h; exact cover5_1610
  · cases h; exact cover5_1611
  · cases h; exact cover5_1612
  · cases h; exact cover5_1613
  · cases h; exact cover5_1614
  · cases h; exact cover5_1615
  · cases h; exact cover5_1616
  · cases h; exact cover5_1617
  · cases h; exact cover5_1618
  · cases h; exact cover5_1619
  · cases h; exact cover5_1620
  · cases h; exact cover5_1621
  · cases h; exact cover5_1622
  · cases h; exact cover5_1623
  · cases h; exact cover5_1624
  · cases h; exact cover5_1625
  · cases h; exact cover5_1626
  · cases h; exact cover5_1627
  · cases h; exact cover5_1628
  · cases h; exact cover5_1629
  · cases h; exact cover5_1630
  · cases h; exact cover5_1631
  · cases h; exact cover5_1632
  · cases h; exact cover5_1633
  · cases h; exact cover5_1634
  · cases h; exact cover5_1635
  · cases h; exact cover5_1636
  · cases h; exact cover5_1637
  · cases h; exact cover5_1638
  · cases h; exact cover5_1639
  · cases h; exact cover5_1640
  · cases h; exact cover5_1641
  · cases h; exact cover5_1642
  · cases h; exact cover5_1643
  · cases h; exact cover5_1644
  · cases h; exact cover5_1645
  · cases h; exact cover5_1646
  · cases h; exact cover5_1647
  · cases h; exact cover5_1648
  · cases h; exact cover5_1649
  · cases h; exact cover5_1650
  · cases h; exact cover5_1651
  · cases h; exact cover5_1652
  · cases h; exact cover5_1653
  · cases h; exact cover5_1654
  · cases h; exact cover5_1655
  · cases h; exact cover5_1656
  · cases h; exact cover5_1657
  · cases h; exact cover5_1658
  · cases h; exact cover5_1659
  · cases h; exact cover5_1660
  · cases h; exact cover5_1661
  · cases h; exact cover5_1662
  · cases h; exact cover5_1663

def cover5Block27 : List (Nat × Nat × Nat) := [
  (596, 649, 2),
  (340, 8577, 1),
  (340, 9097, 1),
  (340, 287625, 1),
  (596, 287105, 2),
  (596, 287617, 2),
  (596, 287113, 2),
  (340, 286861, 1),
  (340, 270989, 1),
  (340, 25229, 1),
  (596, 287365, 2),
  (596, 8333, 2),
  (596, 270477, 2),
  (596, 24717, 2),
  (596, 8845, 2),
  (340, 262533, 1),
  (340, 17285, 1),
  (340, 278925, 1),
  (340, 909, 1),
  (596, 901, 2),
  (596, 16781, 2),
  (340, 287621, 1),
  (340, 24973, 1),
  (596, 287109, 2),
  (596, 25477, 2),
  (596, 8589, 2),
  (596, 271245, 2),
  (660, 286849, 2),
  (660, 270977, 2),
  (660, 25217, 2),
  (660, 287361, 2),
  (660, 8329, 2),
  (660, 278913, 2),
  (660, 263049, 2),
  (660, 24961, 2),
  (660, 287105, 2),
  (660, 25473, 2),
  (660, 24969, 2),
  (660, 271241, 2),
  (660, 16517, 2),
  (660, 141, 2),
  (660, 16525, 2),
  (660, 25221, 2),
  (660, 8333, 2),
  (660, 263045, 2),
  (660, 279429, 2),
  (660, 263053, 2),
  (340, 3, 1),
  (340, 262147, 1),
  (340, 279051, 1),
  (596, 279043, 2),
  (596, 278539, 2),
  (596, 262667, 2),
  (340, 286987, 1),
  (340, 271115, 1),
  (340, 25355, 1),
  (596, 287491, 2),
  (596, 8459, 2),
  (596, 270603, 2),
  (596, 24843, 2),
  (596, 8971, 2),
  (340, 287239, 1),
  (340, 270863, 1),
  (340, 25103, 1)
]

theorem cover5Block27_ok : ∀ labs bits prev,
    (labs, bits, prev) ∈ cover5Block27 →
    coverUntil 7 keys7 3 5 labs bits prev = true := by
  intro labs bits prev h
  simp only [cover5Block27, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · cases h; exact cover5_1664
  · cases h; exact cover5_1665
  · cases h; exact cover5_1666
  · cases h; exact cover5_1667
  · cases h; exact cover5_1668
  · cases h; exact cover5_1669
  · cases h; exact cover5_1670
  · cases h; exact cover5_1671
  · cases h; exact cover5_1672
  · cases h; exact cover5_1673
  · cases h; exact cover5_1674
  · cases h; exact cover5_1675
  · cases h; exact cover5_1676
  · cases h; exact cover5_1677
  · cases h; exact cover5_1678
  · cases h; exact cover5_1679
  · cases h; exact cover5_1680
  · cases h; exact cover5_1681
  · cases h; exact cover5_1682
  · cases h; exact cover5_1683
  · cases h; exact cover5_1684
  · cases h; exact cover5_1685
  · cases h; exact cover5_1686
  · cases h; exact cover5_1687
  · cases h; exact cover5_1688
  · cases h; exact cover5_1689
  · cases h; exact cover5_1690
  · cases h; exact cover5_1691
  · cases h; exact cover5_1692
  · cases h; exact cover5_1693
  · cases h; exact cover5_1694
  · cases h; exact cover5_1695
  · cases h; exact cover5_1696
  · cases h; exact cover5_1697
  · cases h; exact cover5_1698
  · cases h; exact cover5_1699
  · cases h; exact cover5_1700
  · cases h; exact cover5_1701
  · cases h; exact cover5_1702
  · cases h; exact cover5_1703
  · cases h; exact cover5_1704
  · cases h; exact cover5_1705
  · cases h; exact cover5_1706
  · cases h; exact cover5_1707
  · cases h; exact cover5_1708
  · cases h; exact cover5_1709
  · cases h; exact cover5_1710
  · cases h; exact cover5_1711
  · cases h; exact cover5_1712
  · cases h; exact cover5_1713
  · cases h; exact cover5_1714
  · cases h; exact cover5_1715
  · cases h; exact cover5_1716
  · cases h; exact cover5_1717
  · cases h; exact cover5_1718
  · cases h; exact cover5_1719
  · cases h; exact cover5_1720
  · cases h; exact cover5_1721
  · cases h; exact cover5_1722
  · cases h; exact cover5_1723
  · cases h; exact cover5_1724
  · cases h; exact cover5_1725
  · cases h; exact cover5_1726
  · cases h; exact cover5_1727

def cover5Block28 : List (Nat × Nat × Nat) := [
  (596, 8711, 2),
  (596, 270855, 2),
  (596, 25095, 2),
  (596, 286735, 2),
  (596, 8719, 2),
  (340, 279303, 1),
  (340, 278799, 1),
  (340, 17167, 1),
  (596, 16647, 2),
  (596, 278791, 2),
  (596, 17159, 2),
  (596, 16655, 2),
  (596, 262927, 2),
  (340, 270599, 1),
  (340, 25351, 1),
  (340, 24847, 1),
  (340, 8975, 1),
  (340, 25359, 1),
  (596, 24839, 2),
  (596, 8967, 2),
  (596, 8463, 2),
  (660, 8707, 2),
  (660, 8203, 2),
  (660, 8715, 2),
  (660, 16643, 2),
  (660, 267, 2),
  (660, 16651, 2),
  (660, 25347, 2),
  (660, 8459, 2),
  (660, 16391, 2),
  (660, 519, 2),
  (660, 16903, 2),
  (660, 8711, 2),
  (660, 24591, 2),
  (660, 16647, 2),
  (660, 783, 2),
  (340, 286851, 1),
  (340, 8835, 1),
  (340, 24715, 1),
  (340, 270987, 1),
  (596, 24707, 2),
  (596, 270475, 2),
  (340, 16771, 1),
  (340, 263043, 1),
  (340, 278923, 1),
  (340, 907, 1),
  (596, 899, 2),
  (596, 262539, 2),
  (340, 287619, 1),
  (340, 270731, 1),
  (596, 287107, 2),
  (596, 271235, 2),
  (596, 8587, 2),
  (596, 25483, 2),
  (340, 279175, 1),
  (340, 278671, 1),
  (340, 262799, 1),
  (596, 262279, 2),
  (596, 278663, 2),
  (596, 262791, 2),
  (596, 262287, 2),
  (596, 17039, 2),
  (340, 24711, 1),
  (340, 270983, 1)
]

theorem cover5Block28_ok : ∀ labs bits prev,
    (labs, bits, prev) ∈ cover5Block28 →
    coverUntil 7 keys7 3 5 labs bits prev = true := by
  intro labs bits prev h
  simp only [cover5Block28, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · cases h; exact cover5_1728
  · cases h; exact cover5_1729
  · cases h; exact cover5_1730
  · cases h; exact cover5_1731
  · cases h; exact cover5_1732
  · cases h; exact cover5_1733
  · cases h; exact cover5_1734
  · cases h; exact cover5_1735
  · cases h; exact cover5_1736
  · cases h; exact cover5_1737
  · cases h; exact cover5_1738
  · cases h; exact cover5_1739
  · cases h; exact cover5_1740
  · cases h; exact cover5_1741
  · cases h; exact cover5_1742
  · cases h; exact cover5_1743
  · cases h; exact cover5_1744
  · cases h; exact cover5_1745
  · cases h; exact cover5_1746
  · cases h; exact cover5_1747
  · cases h; exact cover5_1748
  · cases h; exact cover5_1749
  · cases h; exact cover5_1750
  · cases h; exact cover5_1751
  · cases h; exact cover5_1752
  · cases h; exact cover5_1753
  · cases h; exact cover5_1754
  · cases h; exact cover5_1755
  · cases h; exact cover5_1756
  · cases h; exact cover5_1757
  · cases h; exact cover5_1758
  · cases h; exact cover5_1759
  · cases h; exact cover5_1760
  · cases h; exact cover5_1761
  · cases h; exact cover5_1762
  · cases h; exact cover5_1763
  · cases h; exact cover5_1764
  · cases h; exact cover5_1765
  · cases h; exact cover5_1766
  · cases h; exact cover5_1767
  · cases h; exact cover5_1768
  · cases h; exact cover5_1769
  · cases h; exact cover5_1770
  · cases h; exact cover5_1771
  · cases h; exact cover5_1772
  · cases h; exact cover5_1773
  · cases h; exact cover5_1774
  · cases h; exact cover5_1775
  · cases h; exact cover5_1776
  · cases h; exact cover5_1777
  · cases h; exact cover5_1778
  · cases h; exact cover5_1779
  · cases h; exact cover5_1780
  · cases h; exact cover5_1781
  · cases h; exact cover5_1782
  · cases h; exact cover5_1783
  · cases h; exact cover5_1784
  · cases h; exact cover5_1785
  · cases h; exact cover5_1786
  · cases h; exact cover5_1787
  · cases h; exact cover5_1788
  · cases h; exact cover5_1789
  · cases h; exact cover5_1790
  · cases h; exact cover5_1791

def cover5Block29 : List (Nat × Nat × Nat) := [
  (340, 270479, 1),
  (340, 8847, 1),
  (340, 270991, 1),
  (596, 270471, 2),
  (596, 8839, 2),
  (596, 8335, 2),
  (340, 278919, 1),
  (340, 903, 1),
  (340, 262543, 1),
  (340, 16783, 1),
  (340, 278927, 1),
  (596, 262535, 2),
  (596, 16775, 2),
  (596, 399, 2),
  (660, 262275, 2),
  (660, 139, 2),
  (660, 262283, 2),
  (660, 270979, 2),
  (660, 8331, 2),
  (660, 278915, 2),
  (660, 395, 2),
  (660, 135, 2),
  (660, 262279, 2),
  (660, 16519, 2),
  (660, 647, 2),
  (660, 143, 2),
  (660, 279183, 2),
  (660, 270735, 2),
  (660, 25487, 2),
  (676, 270849, 2),
  (676, 25089, 2),
  (676, 8201, 2),
  (676, 286729, 2),
  (676, 278785, 2),
  (676, 17153, 2),
  (676, 265, 2),
  (676, 262921, 2),
  (676, 24833, 2),
  (676, 8961, 2),
  (676, 25345, 2),
  (676, 16389, 2),
  (676, 517, 2),
  (676, 13, 2),
  (676, 286725, 2),
  (676, 270861, 2),
  (676, 262917, 2),
  (676, 278797, 2),
  (676, 278657, 2),
  (676, 262785, 2),
  (676, 137, 2),
  (676, 17033, 2),
  (676, 270465, 2),
  (676, 8833, 2),
  (676, 270977, 2),
  (676, 262529, 2),
  (676, 16769, 2),
  (676, 278913, 2),
  (676, 133, 2),
  (676, 141, 2),
  (676, 279181, 2),
  (676, 8581, 2),
  (676, 270733, 2),
  (676, 287629, 2),
  (676, 262147, 2)
]

theorem cover5Block29_ok : ∀ labs bits prev,
    (labs, bits, prev) ∈ cover5Block29 →
    coverUntil 7 keys7 3 5 labs bits prev = true := by
  intro labs bits prev h
  simp only [cover5Block29, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · cases h; exact cover5_1792
  · cases h; exact cover5_1793
  · cases h; exact cover5_1794
  · cases h; exact cover5_1795
  · cases h; exact cover5_1796
  · cases h; exact cover5_1797
  · cases h; exact cover5_1798
  · cases h; exact cover5_1799
  · cases h; exact cover5_1800
  · cases h; exact cover5_1801
  · cases h; exact cover5_1802
  · cases h; exact cover5_1803
  · cases h; exact cover5_1804
  · cases h; exact cover5_1805
  · cases h; exact cover5_1806
  · cases h; exact cover5_1807
  · cases h; exact cover5_1808
  · cases h; exact cover5_1809
  · cases h; exact cover5_1810
  · cases h; exact cover5_1811
  · cases h; exact cover5_1812
  · cases h; exact cover5_1813
  · cases h; exact cover5_1814
  · cases h; exact cover5_1815
  · cases h; exact cover5_1816
  · cases h; exact cover5_1817
  · cases h; exact cover5_1818
  · cases h; exact cover5_1819
  · cases h; exact cover5_1820
  · cases h; exact cover5_1821
  · cases h; exact cover5_1822
  · cases h; exact cover5_1823
  · cases h; exact cover5_1824
  · cases h; exact cover5_1825
  · cases h; exact cover5_1826
  · cases h; exact cover5_1827
  · cases h; exact cover5_1828
  · cases h; exact cover5_1829
  · cases h; exact cover5_1830
  · cases h; exact cover5_1831
  · cases h; exact cover5_1832
  · cases h; exact cover5_1833
  · cases h; exact cover5_1834
  · cases h; exact cover5_1835
  · cases h; exact cover5_1836
  · cases h; exact cover5_1837
  · cases h; exact cover5_1838
  · cases h; exact cover5_1839
  · cases h; exact cover5_1840
  · cases h; exact cover5_1841
  · cases h; exact cover5_1842
  · cases h; exact cover5_1843
  · cases h; exact cover5_1844
  · cases h; exact cover5_1845
  · cases h; exact cover5_1846
  · cases h; exact cover5_1847
  · cases h; exact cover5_1848
  · cases h; exact cover5_1849
  · cases h; exact cover5_1850
  · cases h; exact cover5_1851
  · cases h; exact cover5_1852
  · cases h; exact cover5_1853
  · cases h; exact cover5_1854
  · cases h; exact cover5_1855

def cover5Block30 : List (Nat × Nat × Nat) := [
  (676, 515, 2),
  (676, 11, 2),
  (676, 286723, 2),
  (676, 25099, 2),
  (676, 259, 2),
  (676, 267, 2),
  (676, 279307, 2),
  (676, 7, 2),
  (676, 519, 2),
  (676, 279055, 2),
  (676, 24839, 2),
  (676, 271111, 2),
  (676, 270607, 2),
  (676, 25359, 2),
  (676, 17027, 2),
  (676, 278667, 2),
  (676, 8579, 2),
  (676, 24971, 2),
  (676, 287627, 2),
  (676, 270471, 2),
  (676, 25223, 2),
  (676, 24719, 2),
  (676, 270991, 2),
  (676, 278927, 2),
  (676, 263055, 2),
  (676, 17295, 2),
  (676, 287623, 2),
  (676, 9103, 2),
  (680, 8704, 2),
  (680, 270848, 2),
  (680, 25088, 2),
  (680, 286728, 2),
  (680, 8712, 2),
  (680, 16640, 2),
  (680, 278784, 2),
  (680, 17152, 2),
  (680, 16648, 2),
  (680, 262920, 2),
  (680, 24832, 2),
  (680, 8960, 2),
  (680, 8456, 2),
  (680, 16900, 2),
  (680, 12, 2),
  (680, 286724, 2),
  (680, 8708, 2),
  (680, 24588, 2),
  (680, 270860, 2),
  (680, 16644, 2),
  (680, 262916, 2),
  (680, 278796, 2),
  (680, 780, 2),
  (680, 262272, 2),
  (680, 278656, 2),
  (680, 262784, 2),
  (680, 262280, 2),
  (680, 17032, 2),
  (680, 270464, 2),
  (680, 8832, 2),
  (680, 8328, 2),
  (680, 262528, 2),
  (680, 16768, 2),
  (680, 392, 2),
  (680, 262276, 2),
  (680, 16516, 2)
]

theorem cover5Block30_ok : ∀ labs bits prev,
    (labs, bits, prev) ∈ cover5Block30 →
    coverUntil 7 keys7 3 5 labs bits prev = true := by
  intro labs bits prev h
  simp only [cover5Block30, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · cases h; exact cover5_1856
  · cases h; exact cover5_1857
  · cases h; exact cover5_1858
  · cases h; exact cover5_1859
  · cases h; exact cover5_1860
  · cases h; exact cover5_1861
  · cases h; exact cover5_1862
  · cases h; exact cover5_1863
  · cases h; exact cover5_1864
  · cases h; exact cover5_1865
  · cases h; exact cover5_1866
  · cases h; exact cover5_1867
  · cases h; exact cover5_1868
  · cases h; exact cover5_1869
  · cases h; exact cover5_1870
  · cases h; exact cover5_1871
  · cases h; exact cover5_1872
  · cases h; exact cover5_1873
  · cases h; exact cover5_1874
  · cases h; exact cover5_1875
  · cases h; exact cover5_1876
  · cases h; exact cover5_1877
  · cases h; exact cover5_1878
  · cases h; exact cover5_1879
  · cases h; exact cover5_1880
  · cases h; exact cover5_1881
  · cases h; exact cover5_1882
  · cases h; exact cover5_1883
  · cases h; exact cover5_1884
  · cases h; exact cover5_1885
  · cases h; exact cover5_1886
  · cases h; exact cover5_1887
  · cases h; exact cover5_1888
  · cases h; exact cover5_1889
  · cases h; exact cover5_1890
  · cases h; exact cover5_1891
  · cases h; exact cover5_1892
  · cases h; exact cover5_1893
  · cases h; exact cover5_1894
  · cases h; exact cover5_1895
  · cases h; exact cover5_1896
  · cases h; exact cover5_1897
  · cases h; exact cover5_1898
  · cases h; exact cover5_1899
  · cases h; exact cover5_1900
  · cases h; exact cover5_1901
  · cases h; exact cover5_1902
  · cases h; exact cover5_1903
  · cases h; exact cover5_1904
  · cases h; exact cover5_1905
  · cases h; exact cover5_1906
  · cases h; exact cover5_1907
  · cases h; exact cover5_1908
  · cases h; exact cover5_1909
  · cases h; exact cover5_1910
  · cases h; exact cover5_1911
  · cases h; exact cover5_1912
  · cases h; exact cover5_1913
  · cases h; exact cover5_1914
  · cases h; exact cover5_1915
  · cases h; exact cover5_1916
  · cases h; exact cover5_1917
  · cases h; exact cover5_1918
  · cases h; exact cover5_1919

def cover5Block31 : List (Nat × Nat × Nat) := [
  (680, 644, 2),
  (680, 8580, 2),
  (680, 25484, 2),
  (680, 287628, 2),
  (680, 262658, 2),
  (680, 10, 2),
  (680, 286722, 2),
  (680, 8706, 2),
  (680, 270346, 2),
  (680, 25098, 2),
  (680, 262402, 2),
  (680, 16642, 2),
  (680, 770, 2),
  (680, 6, 2),
  (680, 278534, 2),
  (680, 279054, 2),
  (680, 24838, 2),
  (680, 270606, 2),
  (680, 262274, 2),
  (680, 17026, 2),
  (680, 278666, 2),
  (680, 650, 2),
  (680, 8578, 2),
  (680, 271242, 2),
  (680, 287626, 2),
  (680, 270470, 2),
  (680, 24718, 2),
  (680, 390, 2),
  (680, 279430, 2),
  (680, 279438, 2),
  (680, 287622, 2),
  (680, 271246, 2),
  (680, 25486, 2),
  (680, 278529, 2),
  (680, 9, 2),
  (680, 270337, 2),
  (680, 24577, 2),
  (680, 8705, 2),
  (680, 16641, 2),
  (680, 262913, 2),
  (680, 262409, 2),
  (680, 17161, 2),
  (680, 5, 2),
  (680, 262661, 2),
  (680, 279053, 2),
  (680, 8965, 2),
  (680, 270605, 2),
  (680, 262273, 2),
  (680, 17025, 2),
  (680, 16521, 2),
  (680, 262793, 2),
  (680, 8577, 2),
  (680, 287113, 2),
  (680, 287625, 2),
  (680, 8325, 2),
  (680, 287365, 2),
  (680, 287373, 2),
  (680, 262533, 2),
  (680, 909, 2),
  (680, 287621, 2),
  (680, 287117, 2),
  (680, 25485, 2),
  (680, 3, 2),
  (680, 16899, 2)
]

theorem cover5Block31_ok : ∀ labs bits prev,
    (labs, bits, prev) ∈ cover5Block31 →
    coverUntil 7 keys7 3 5 labs bits prev = true := by
  intro labs bits prev h
  simp only [cover5Block31, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · cases h; exact cover5_1920
  · cases h; exact cover5_1921
  · cases h; exact cover5_1922
  · cases h; exact cover5_1923
  · cases h; exact cover5_1924
  · cases h; exact cover5_1925
  · cases h; exact cover5_1926
  · cases h; exact cover5_1927
  · cases h; exact cover5_1928
  · cases h; exact cover5_1929
  · cases h; exact cover5_1930
  · cases h; exact cover5_1931
  · cases h; exact cover5_1932
  · cases h; exact cover5_1933
  · cases h; exact cover5_1934
  · cases h; exact cover5_1935
  · cases h; exact cover5_1936
  · cases h; exact cover5_1937
  · cases h; exact cover5_1938
  · cases h; exact cover5_1939
  · cases h; exact cover5_1940
  · cases h; exact cover5_1941
  · cases h; exact cover5_1942
  · cases h; exact cover5_1943
  · cases h; exact cover5_1944
  · cases h; exact cover5_1945
  · cases h; exact cover5_1946
  · cases h; exact cover5_1947
  · cases h; exact cover5_1948
  · cases h; exact cover5_1949
  · cases h; exact cover5_1950
  · cases h; exact cover5_1951
  · cases h; exact cover5_1952
  · cases h; exact cover5_1953
  · cases h; exact cover5_1954
  · cases h; exact cover5_1955
  · cases h; exact cover5_1956
  · cases h; exact cover5_1957
  · cases h; exact cover5_1958
  · cases h; exact cover5_1959
  · cases h; exact cover5_1960
  · cases h; exact cover5_1961
  · cases h; exact cover5_1962
  · cases h; exact cover5_1963
  · cases h; exact cover5_1964
  · cases h; exact cover5_1965
  · cases h; exact cover5_1966
  · cases h; exact cover5_1967
  · cases h; exact cover5_1968
  · cases h; exact cover5_1969
  · cases h; exact cover5_1970
  · cases h; exact cover5_1971
  · cases h; exact cover5_1972
  · cases h; exact cover5_1973
  · cases h; exact cover5_1974
  · cases h; exact cover5_1975
  · cases h; exact cover5_1976
  · cases h; exact cover5_1977
  · cases h; exact cover5_1978
  · cases h; exact cover5_1979
  · cases h; exact cover5_1980
  · cases h; exact cover5_1981
  · cases h; exact cover5_1982
  · cases h; exact cover5_1983

def cover5Block32 : List (Nat × Nat × Nat) := [
  (680, 279051, 2),
  (680, 8451, 2),
  (680, 287491, 2),
  (680, 287499, 2),
  (680, 8719, 2),
  (680, 270863, 2),
  (680, 25103, 2),
  (680, 16655, 2),
  (680, 278799, 2),
  (680, 17167, 2),
  (680, 270599, 2),
  (680, 287495, 2),
  (680, 24847, 2),
  (680, 8975, 2),
  (680, 8835, 2),
  (680, 24715, 2),
  (680, 16771, 2),
  (680, 907, 2),
  (680, 287619, 2),
  (680, 287115, 2),
  (680, 271243, 2),
  (680, 262287, 2),
  (680, 278671, 2),
  (680, 262799, 2),
  (680, 24711, 2),
  (680, 287367, 2),
  (680, 270479, 2),
  (680, 8847, 2),
  (680, 903, 2),
  (680, 279431, 2),
  (680, 262543, 2),
  (680, 16783, 2),
  (341, 0, 1),
  (341, 262144, 1),
  (341, 16384, 1),
  (341, 512, 1),
  (341, 8, 1),
  (341, 279048, 1),
  (597, 0, 2),
  (597, 279040, 2),
  (597, 278536, 2),
  (597, 262664, 2),
  (597, 16904, 2),
  (597, 279048, 2),
  (341, 8192, 1),
  (341, 286720, 1),
  (341, 287240, 1),
  (597, 8712, 2),
  (597, 270856, 2),
  (597, 25096, 2),
  (341, 256, 1),
  (341, 262912, 1),
  (341, 279304, 1),
  (597, 16648, 2),
  (597, 278792, 2),
  (597, 17160, 2),
  (341, 4, 1),
  (341, 262156, 1),
  (341, 279052, 1),
  (597, 16900, 2),
  (597, 279044, 2),
  (597, 16908, 2),
  (341, 270596, 1),
  (341, 286980, 1)
]

theorem cover5Block32_ok : ∀ labs bits prev,
    (labs, bits, prev) ∈ cover5Block32 →
    coverUntil 7 keys7 3 5 labs bits prev = true := by
  intro labs bits prev h
  simp only [cover5Block32, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · cases h; exact cover5_1984
  · cases h; exact cover5_1985
  · cases h; exact cover5_1986
  · cases h; exact cover5_1987
  · cases h; exact cover5_1988
  · cases h; exact cover5_1989
  · cases h; exact cover5_1990
  · cases h; exact cover5_1991
  · cases h; exact cover5_1992
  · cases h; exact cover5_1993
  · cases h; exact cover5_1994
  · cases h; exact cover5_1995
  · cases h; exact cover5_1996
  · cases h; exact cover5_1997
  · cases h; exact cover5_1998
  · cases h; exact cover5_1999
  · cases h; exact cover5_2000
  · cases h; exact cover5_2001
  · cases h; exact cover5_2002
  · cases h; exact cover5_2003
  · cases h; exact cover5_2004
  · cases h; exact cover5_2005
  · cases h; exact cover5_2006
  · cases h; exact cover5_2007
  · cases h; exact cover5_2008
  · cases h; exact cover5_2009
  · cases h; exact cover5_2010
  · cases h; exact cover5_2011
  · cases h; exact cover5_2012
  · cases h; exact cover5_2013
  · cases h; exact cover5_2014
  · cases h; exact cover5_2015
  · cases h; exact cover5_2016
  · cases h; exact cover5_2017
  · cases h; exact cover5_2018
  · cases h; exact cover5_2019
  · cases h; exact cover5_2020
  · cases h; exact cover5_2021
  · cases h; exact cover5_2022
  · cases h; exact cover5_2023
  · cases h; exact cover5_2024
  · cases h; exact cover5_2025
  · cases h; exact cover5_2026
  · cases h; exact cover5_2027
  · cases h; exact cover5_2028
  · cases h; exact cover5_2029
  · cases h; exact cover5_2030
  · cases h; exact cover5_2031
  · cases h; exact cover5_2032
  · cases h; exact cover5_2033
  · cases h; exact cover5_2034
  · cases h; exact cover5_2035
  · cases h; exact cover5_2036
  · cases h; exact cover5_2037
  · cases h; exact cover5_2038
  · cases h; exact cover5_2039
  · cases h; exact cover5_2040
  · cases h; exact cover5_2041
  · cases h; exact cover5_2042
  · cases h; exact cover5_2043
  · cases h; exact cover5_2044
  · cases h; exact cover5_2045
  · cases h; exact cover5_2046
  · cases h; exact cover5_2047

def cover5Block33 : List (Nat × Nat × Nat) := [
  (341, 271108, 1),
  (341, 270604, 1),
  (341, 25356, 1),
  (597, 8452, 2),
  (597, 270596, 2),
  (597, 287500, 2),
  (661, 262144, 2),
  (661, 16896, 2),
  (661, 16392, 2),
  (661, 520, 2),
  (661, 16904, 2),
  (661, 8448, 2),
  (661, 25344, 2),
  (661, 287496, 2),
  (661, 8196, 2),
  (661, 24588, 2),
  (661, 287244, 2),
  (661, 260, 2),
  (661, 780, 2),
  (661, 279308, 2),
  (661, 8452, 2),
  (661, 287492, 2),
  (661, 286988, 2),
  (661, 271116, 2),
  (661, 25356, 2),
  (661, 287500, 2),
  (341, 128, 1),
  (341, 17024, 1),
  (341, 279176, 1),
  (597, 262280, 2),
  (597, 278664, 2),
  (597, 262792, 2),
  (341, 8576, 1),
  (341, 287616, 1),
  (341, 287624, 1),
  (597, 287104, 2),
  (597, 271232, 2),
  (597, 25472, 2),
  (597, 287616, 2),
  (597, 8584, 2),
  (341, 8844, 1),
  (341, 270988, 1),
  (341, 25228, 1),
  (597, 8836, 2),
  (597, 8332, 2),
  (597, 8844, 2),
  (341, 16780, 1),
  (341, 278924, 1),
  (341, 17292, 1),
  (597, 16772, 2),
  (597, 396, 2),
  (597, 16780, 2),
  (341, 270724, 1),
  (341, 287620, 1),
  (341, 24972, 1),
  (341, 9100, 1),
  (597, 25476, 2),
  (597, 8588, 2),
  (661, 270976, 2),
  (661, 25216, 2),
  (661, 8328, 2),
  (661, 286856, 2),
  (661, 278912, 2),
  (661, 17280, 2)
]

theorem cover5Block33_ok : ∀ labs bits prev,
    (labs, bits, prev) ∈ cover5Block33 →
    coverUntil 7 keys7 3 5 labs bits prev = true := by
  intro labs bits prev h
  simp only [cover5Block33, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · cases h; exact cover5_2048
  · cases h; exact cover5_2049
  · cases h; exact cover5_2050
  · cases h; exact cover5_2051
  · cases h; exact cover5_2052
  · cases h; exact cover5_2053
  · cases h; exact cover5_2054
  · cases h; exact cover5_2055
  · cases h; exact cover5_2056
  · cases h; exact cover5_2057
  · cases h; exact cover5_2058
  · cases h; exact cover5_2059
  · cases h; exact cover5_2060
  · cases h; exact cover5_2061
  · cases h; exact cover5_2062
  · cases h; exact cover5_2063
  · cases h; exact cover5_2064
  · cases h; exact cover5_2065
  · cases h; exact cover5_2066
  · cases h; exact cover5_2067
  · cases h; exact cover5_2068
  · cases h; exact cover5_2069
  · cases h; exact cover5_2070
  · cases h; exact cover5_2071
  · cases h; exact cover5_2072
  · cases h; exact cover5_2073
  · cases h; exact cover5_2074
  · cases h; exact cover5_2075
  · cases h; exact cover5_2076
  · cases h; exact cover5_2077
  · cases h; exact cover5_2078
  · cases h; exact cover5_2079
  · cases h; exact cover5_2080
  · cases h; exact cover5_2081
  · cases h; exact cover5_2082
  · cases h; exact cover5_2083
  · cases h; exact cover5_2084
  · cases h; exact cover5_2085
  · cases h; exact cover5_2086
  · cases h; exact cover5_2087
  · cases h; exact cover5_2088
  · cases h; exact cover5_2089
  · cases h; exact cover5_2090
  · cases h; exact cover5_2091
  · cases h; exact cover5_2092
  · cases h; exact cover5_2093
  · cases h; exact cover5_2094
  · cases h; exact cover5_2095
  · cases h; exact cover5_2096
  · cases h; exact cover5_2097
  · cases h; exact cover5_2098
  · cases h; exact cover5_2099
  · cases h; exact cover5_2100
  · cases h; exact cover5_2101
  · cases h; exact cover5_2102
  · cases h; exact cover5_2103
  · cases h; exact cover5_2104
  · cases h; exact cover5_2105
  · cases h; exact cover5_2106
  · cases h; exact cover5_2107
  · cases h; exact cover5_2108
  · cases h; exact cover5_2109
  · cases h; exact cover5_2110
  · cases h; exact cover5_2111

def cover5Block34 : List (Nat × Nat × Nat) := [
  (661, 392, 2),
  (661, 263048, 2),
  (661, 24960, 2),
  (661, 9088, 2),
  (661, 25472, 2),
  (661, 16516, 2),
  (661, 644, 2),
  (661, 140, 2),
  (661, 286852, 2),
  (661, 270988, 2),
  (661, 263044, 2),
  (661, 278924, 2),
  (341, 2, 1),
  (341, 16394, 1),
  (341, 279050, 1),
  (597, 262658, 2),
  (597, 279042, 2),
  (597, 262666, 2),
  (341, 8970, 1),
  (341, 271114, 1),
  (341, 25354, 1),
  (597, 8962, 2),
  (597, 8458, 2),
  (597, 8970, 2),
  (341, 8198, 1),
  (341, 286734, 1),
  (341, 287246, 1),
  (597, 286726, 2),
  (597, 8710, 2),
  (597, 270350, 2),
  (597, 24590, 2),
  (597, 286734, 2),
  (341, 17158, 1),
  (341, 279302, 1),
  (341, 17166, 1),
  (597, 16646, 2),
  (597, 774, 2),
  (597, 17158, 2),
  (341, 270598, 1),
  (341, 25350, 1),
  (341, 286990, 1),
  (341, 8974, 1),
  (597, 8966, 2),
  (597, 24846, 2),
  (661, 8706, 2),
  (661, 287234, 2),
  (661, 270346, 2),
  (661, 24586, 2),
  (661, 16642, 2),
  (661, 770, 2),
  (661, 266, 2),
  (661, 286978, 2),
  (661, 271114, 2),
  (661, 278534, 2),
  (661, 518, 2),
  (661, 16398, 2),
  (661, 262670, 2),
  (661, 24582, 2),
  (661, 8206, 2),
  (661, 24590, 2),
  (661, 279302, 2),
  (661, 262414, 2),
  (341, 24706, 1),
  (341, 286850, 1)
]

theorem cover5Block34_ok : ∀ labs bits prev,
    (labs, bits, prev) ∈ cover5Block34 →
    coverUntil 7 keys7 3 5 labs bits prev = true := by
  intro labs bits prev h
  simp only [cover5Block34, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · cases h; exact cover5_2112
  · cases h; exact cover5_2113
  · cases h; exact cover5_2114
  · cases h; exact cover5_2115
  · cases h; exact cover5_2116
  · cases h; exact cover5_2117
  · cases h; exact cover5_2118
  · cases h; exact cover5_2119
  · cases h; exact cover5_2120
  · cases h; exact cover5_2121
  · cases h; exact cover5_2122
  · cases h; exact cover5_2123
  · cases h; exact cover5_2124
  · cases h; exact cover5_2125
  · cases h; exact cover5_2126
  · cases h; exact cover5_2127
  · cases h; exact cover5_2128
  · cases h; exact cover5_2129
  · cases h; exact cover5_2130
  · cases h; exact cover5_2131
  · cases h; exact cover5_2132
  · cases h; exact cover5_2133
  · cases h; exact cover5_2134
  · cases h; exact cover5_2135
  · cases h; exact cover5_2136
  · cases h; exact cover5_2137
  · cases h; exact cover5_2138
  · cases h; exact cover5_2139
  · cases h; exact cover5_2140
  · cases h; exact cover5_2141
  · cases h; exact cover5_2142
  · cases h; exact cover5_2143
  · cases h; exact cover5_2144
  · cases h; exact cover5_2145
  · cases h; exact cover5_2146
  · cases h; exact cover5_2147
  · cases h; exact cover5_2148
  · cases h; exact cover5_2149
  · cases h; exact cover5_2150
  · cases h; exact cover5_2151
  · cases h; exact cover5_2152
  · cases h; exact cover5_2153
  · cases h; exact cover5_2154
  · cases h; exact cover5_2155
  · cases h; exact cover5_2156
  · cases h; exact cover5_2157
  · cases h; exact cover5_2158
  · cases h; exact cover5_2159
  · cases h; exact cover5_2160
  · cases h; exact cover5_2161
  · cases h; exact cover5_2162
  · cases h; exact cover5_2163
  · cases h; exact cover5_2164
  · cases h; exact cover5_2165
  · cases h; exact cover5_2166
  · cases h; exact cover5_2167
  · cases h; exact cover5_2168
  · cases h; exact cover5_2169
  · cases h; exact cover5_2170
  · cases h; exact cover5_2171
  · cases h; exact cover5_2172
  · cases h; exact cover5_2173
  · cases h; exact cover5_2174
  · cases h; exact cover5_2175

def cover5Block35 : List (Nat × Nat × Nat) := [
  (341, 25218, 1),
  (341, 24714, 1),
  (341, 270986, 1),
  (597, 8322, 2),
  (597, 24706, 2),
  (597, 287370, 2),
  (341, 262538, 1),
  (341, 278922, 1),
  (341, 263050, 1),
  (597, 262530, 2),
  (597, 394, 2),
  (597, 262538, 2),
  (341, 24962, 1),
  (341, 287618, 1),
  (341, 270730, 1),
  (341, 9098, 1),
  (597, 271234, 2),
  (597, 8586, 2),
  (341, 262790, 1),
  (341, 279174, 1),
  (341, 262798, 1),
  (597, 262278, 2),
  (597, 646, 2),
  (597, 262790, 2),
  (341, 24710, 1),
  (341, 270982, 1),
  (341, 286862, 1),
  (341, 8846, 1),
  (597, 8838, 2),
  (597, 270478, 2),
  (341, 278918, 1),
  (341, 263046, 1),
  (341, 17286, 1),
  (341, 262542, 1),
  (341, 16782, 1),
  (341, 910, 1),
  (597, 390, 2),
  (597, 262534, 2),
  (597, 16774, 2),
  (597, 902, 2),
  (597, 398, 2),
  (597, 279438, 2),
  (661, 262274, 2),
  (661, 642, 2),
  (661, 138, 2),
  (661, 286850, 2),
  (661, 25226, 2),
  (661, 386, 2),
  (661, 394, 2),
  (661, 279434, 2),
  (661, 134, 2),
  (661, 646, 2),
  (661, 279182, 2),
  (661, 24966, 2),
  (661, 271238, 2),
  (661, 270734, 2),
  (661, 25486, 2),
  (677, 286720, 2),
  (677, 287232, 2),
  (677, 286728, 2),
  (677, 17152, 2),
  (677, 264, 2),
  (677, 286976, 2),
  (677, 8960, 2)
]

theorem cover5Block35_ok : ∀ labs bits prev,
    (labs, bits, prev) ∈ cover5Block35 →
    coverUntil 7 keys7 3 5 labs bits prev = true := by
  intro labs bits prev h
  simp only [cover5Block35, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · cases h; exact cover5_2176
  · cases h; exact cover5_2177
  · cases h; exact cover5_2178
  · cases h; exact cover5_2179
  · cases h; exact cover5_2180
  · cases h; exact cover5_2181
  · cases h; exact cover5_2182
  · cases h; exact cover5_2183
  · cases h; exact cover5_2184
  · cases h; exact cover5_2185
  · cases h; exact cover5_2186
  · cases h; exact cover5_2187
  · cases h; exact cover5_2188
  · cases h; exact cover5_2189
  · cases h; exact cover5_2190
  · cases h; exact cover5_2191
  · cases h; exact cover5_2192
  · cases h; exact cover5_2193
  · cases h; exact cover5_2194
  · cases h; exact cover5_2195
  · cases h; exact cover5_2196
  · cases h; exact cover5_2197
  · cases h; exact cover5_2198
  · cases h; exact cover5_2199
  · cases h; exact cover5_2200
  · cases h; exact cover5_2201
  · cases h; exact cover5_2202
  · cases h; exact cover5_2203
  · cases h; exact cover5_2204
  · cases h; exact cover5_2205
  · cases h; exact cover5_2206
  · cases h; exact cover5_2207
  · cases h; exact cover5_2208
  · cases h; exact cover5_2209
  · cases h; exact cover5_2210
  · cases h; exact cover5_2211
  · cases h; exact cover5_2212
  · cases h; exact cover5_2213
  · cases h; exact cover5_2214
  · cases h; exact cover5_2215
  · cases h; exact cover5_2216
  · cases h; exact cover5_2217
  · cases h; exact cover5_2218
  · cases h; exact cover5_2219
  · cases h; exact cover5_2220
  · cases h; exact cover5_2221
  · cases h; exact cover5_2222
  · cases h; exact cover5_2223
  · cases h; exact cover5_2224
  · cases h; exact cover5_2225
  · cases h; exact cover5_2226
  · cases h; exact cover5_2227
  · cases h; exact cover5_2228
  · cases h; exact cover5_2229
  · cases h; exact cover5_2230
  · cases h; exact cover5_2231
  · cases h; exact cover5_2232
  · cases h; exact cover5_2233
  · cases h; exact cover5_2234
  · cases h; exact cover5_2235
  · cases h; exact cover5_2236
  · cases h; exact cover5_2237
  · cases h; exact cover5_2238
  · cases h; exact cover5_2239

def cover5Block36 : List (Nat × Nat × Nat) := [
  (677, 24840, 2),
  (677, 271112, 2),
  (677, 516, 2),
  (677, 16396, 2),
  (677, 286724, 2),
  (677, 25092, 2),
  (677, 8204, 2),
  (677, 270860, 2),
  (677, 279300, 2),
  (677, 278796, 2),
  (677, 262924, 2),
  (677, 262784, 2),
  (677, 136, 2),
  (677, 286848, 2),
  (677, 8832, 2),
  (677, 270472, 2),
  (677, 25224, 2),
  (677, 262528, 2),
  (677, 16768, 2),
  (677, 896, 2),
  (677, 132, 2),
  (677, 278660, 2),
  (677, 279180, 2),
  (677, 24964, 2),
  (677, 270732, 2),
  (677, 514, 2),
  (677, 262154, 2),
  (677, 286722, 2),
  (677, 270850, 2),
  (677, 8202, 2),
  (677, 25098, 2),
  (677, 258, 2),
  (677, 278786, 2),
  (677, 279306, 2),
  (677, 262150, 2),
  (677, 16390, 2),
  (677, 14, 2),
  (677, 24838, 2),
  (677, 271110, 2),
  (677, 279170, 2),
  (677, 278666, 2),
  (677, 17034, 2),
  (677, 270722, 2),
  (677, 24970, 2),
  (677, 270470, 2),
  (677, 25222, 2),
  (677, 910, 2),
  (677, 263054, 2),
  (677, 17294, 2),
  (677, 8582, 2),
  (677, 9102, 2),
  (677, 287630, 2),
  (341, 1, 1),
  (341, 521, 1),
  (341, 279049, 1),
  (597, 278529, 2),
  (597, 279041, 2),
  (597, 278537, 2),
  (341, 24841, 1),
  (341, 286985, 1),
  (341, 25353, 1),
  (597, 24833, 2),
  (597, 8457, 2),
  (597, 24841, 2)
]

theorem cover5Block36_ok : ∀ labs bits prev,
    (labs, bits, prev) ∈ cover5Block36 →
    coverUntil 7 keys7 3 5 labs bits prev = true := by
  intro labs bits prev h
  simp only [cover5Block36, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · cases h; exact cover5_2240
  · cases h; exact cover5_2241
  · cases h; exact cover5_2242
  · cases h; exact cover5_2243
  · cases h; exact cover5_2244
  · cases h; exact cover5_2245
  · cases h; exact cover5_2246
  · cases h; exact cover5_2247
  · cases h; exact cover5_2248
  · cases h; exact cover5_2249
  · cases h; exact cover5_2250
  · cases h; exact cover5_2251
  · cases h; exact cover5_2252
  · cases h; exact cover5_2253
  · cases h; exact cover5_2254
  · cases h; exact cover5_2255
  · cases h; exact cover5_2256
  · cases h; exact cover5_2257
  · cases h; exact cover5_2258
  · cases h; exact cover5_2259
  · cases h; exact cover5_2260
  · cases h; exact cover5_2261
  · cases h; exact cover5_2262
  · cases h; exact cover5_2263
  · cases h; exact cover5_2264
  · cases h; exact cover5_2265
  · cases h; exact cover5_2266
  · cases h; exact cover5_2267
  · cases h; exact cover5_2268
  · cases h; exact cover5_2269
  · cases h; exact cover5_2270
  · cases h; exact cover5_2271
  · cases h; exact cover5_2272
  · cases h; exact cover5_2273
  · cases h; exact cover5_2274
  · cases h; exact cover5_2275
  · cases h; exact cover5_2276
  · cases h; exact cover5_2277
  · cases h; exact cover5_2278
  · cases h; exact cover5_2279
  · cases h; exact cover5_2280
  · cases h; exact cover5_2281
  · cases h; exact cover5_2282
  · cases h; exact cover5_2283
  · cases h; exact cover5_2284
  · cases h; exact cover5_2285
  · cases h; exact cover5_2286
  · cases h; exact cover5_2287
  · cases h; exact cover5_2288
  · cases h; exact cover5_2289
  · cases h; exact cover5_2290
  · cases h; exact cover5_2291
  · cases h; exact cover5_2292
  · cases h; exact cover5_2293
  · cases h; exact cover5_2294
  · cases h; exact cover5_2295
  · cases h; exact cover5_2296
  · cases h; exact cover5_2297
  · cases h; exact cover5_2298
  · cases h; exact cover5_2299
  · cases h; exact cover5_2300
  · cases h; exact cover5_2301
  · cases h; exact cover5_2302
  · cases h; exact cover5_2303

def cover5Block37 : List (Nat × Nat × Nat) := [
  (341, 25093, 1),
  (341, 287237, 1),
  (341, 25101, 1),
  (597, 24581, 2),
  (597, 8709, 2),
  (597, 25093, 2),
  (341, 261, 1),
  (341, 262925, 1),
  (341, 279309, 1),
  (597, 16645, 2),
  (597, 262917, 2),
  (597, 262413, 2),
  (597, 781, 2),
  (597, 262925, 2),
  (341, 270597, 1),
  (341, 25349, 1),
  (341, 24845, 1),
  (341, 271117, 1),
  (597, 24837, 2),
  (597, 8973, 2),
  (661, 24577, 2),
  (661, 8705, 2),
  (661, 8201, 2),
  (661, 16641, 2),
  (661, 279297, 2),
  (661, 262409, 2),
  (661, 777, 2),
  (661, 271105, 2),
  (661, 286985, 2),
  (661, 16389, 2),
  (661, 262661, 2),
  (661, 278541, 2),
  (661, 525, 2),
  (661, 287237, 2),
  (661, 270349, 2),
  (661, 773, 2),
  (661, 269, 2),
  (661, 781, 2),
  (341, 270473, 1),
  (341, 286857, 1),
  (341, 270985, 1),
  (597, 270465, 2),
  (597, 8329, 2),
  (597, 270473, 2),
  (341, 897, 1),
  (341, 263041, 1),
  (341, 17281, 1),
  (341, 278921, 1),
  (341, 905, 1),
  (597, 385, 2),
  (597, 897, 2),
  (597, 279433, 2),
  (341, 9089, 1),
  (341, 287617, 1),
  (341, 270729, 1),
  (341, 24969, 1),
  (597, 287105, 2),
  (597, 8585, 2),
  (341, 278661, 1),
  (341, 279173, 1),
  (341, 278669, 1),
  (597, 262277, 2),
  (597, 16517, 2),
  (597, 278661, 2)
]

theorem cover5Block37_ok : ∀ labs bits prev,
    (labs, bits, prev) ∈ cover5Block37 →
    coverUntil 7 keys7 3 5 labs bits prev = true := by
  intro labs bits prev h
  simp only [cover5Block37, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · cases h; exact cover5_2304
  · cases h; exact cover5_2305
  · cases h; exact cover5_2306
  · cases h; exact cover5_2307
  · cases h; exact cover5_2308
  · cases h; exact cover5_2309
  · cases h; exact cover5_2310
  · cases h; exact cover5_2311
  · cases h; exact cover5_2312
  · cases h; exact cover5_2313
  · cases h; exact cover5_2314
  · cases h; exact cover5_2315
  · cases h; exact cover5_2316
  · cases h; exact cover5_2317
  · cases h; exact cover5_2318
  · cases h; exact cover5_2319
  · cases h; exact cover5_2320
  · cases h; exact cover5_2321
  · cases h; exact cover5_2322
  · cases h; exact cover5_2323
  · cases h; exact cover5_2324
  · cases h; exact cover5_2325
  · cases h; exact cover5_2326
  · cases h; exact cover5_2327
  · cases h; exact cover5_2328
  · cases h; exact cover5_2329
  · cases h; exact cover5_2330
  · cases h; exact cover5_2331
  · cases h; exact cover5_2332
  · cases h; exact cover5_2333
  · cases h; exact cover5_2334
  · cases h; exact cover5_2335
  · cases h; exact cover5_2336
  · cases h; exact cover5_2337
  · cases h; exact cover5_2338
  · cases h; exact cover5_2339
  · cases h; exact cover5_2340
  · cases h; exact cover5_2341
  · cases h; exact cover5_2342
  · cases h; exact cover5_2343
  · cases h; exact cover5_2344
  · cases h; exact cover5_2345
  · cases h; exact cover5_2346
  · cases h; exact cover5_2347
  · cases h; exact cover5_2348
  · cases h; exact cover5_2349
  · cases h; exact cover5_2350
  · cases h; exact cover5_2351
  · cases h; exact cover5_2352
  · cases h; exact cover5_2353
  · cases h; exact cover5_2354
  · cases h; exact cover5_2355
  · cases h; exact cover5_2356
  · cases h; exact cover5_2357
  · cases h; exact cover5_2358
  · cases h; exact cover5_2359
  · cases h; exact cover5_2360
  · cases h; exact cover5_2361
  · cases h; exact cover5_2362
  · cases h; exact cover5_2363
  · cases h; exact cover5_2364
  · cases h; exact cover5_2365
  · cases h; exact cover5_2366
  · cases h; exact cover5_2367

def cover5Block38 : List (Nat × Nat × Nat) := [
  (341, 286853, 1),
  (341, 270981, 1),
  (341, 25221, 1),
  (341, 270477, 1),
  (341, 24717, 1),
  (341, 8845, 1),
  (597, 8325, 2),
  (597, 270469, 2),
  (597, 24709, 2),
  (597, 8837, 2),
  (597, 8333, 2),
  (597, 287373, 2),
  (341, 278917, 1),
  (341, 901, 1),
  (341, 16781, 1),
  (341, 263053, 1),
  (597, 16773, 2),
  (597, 262541, 2),
  (661, 262273, 2),
  (661, 16513, 2),
  (661, 137, 2),
  (661, 8321, 2),
  (661, 8329, 2),
  (661, 287369, 2),
  (661, 263041, 2),
  (661, 17289, 2),
  (661, 133, 2),
  (661, 16517, 2),
  (661, 279181, 2),
  (661, 287109, 2),
  (661, 9093, 2),
  (661, 270733, 2),
  (661, 25485, 2),
  (341, 270851, 1),
  (341, 287235, 1),
  (341, 270859, 1),
  (597, 270339, 2),
  (597, 8707, 2),
  (597, 270851, 2),
  (341, 278787, 1),
  (341, 279299, 1),
  (341, 278795, 1),
  (597, 262403, 2),
  (597, 16643, 2),
  (597, 278787, 2),
  (341, 286979, 1),
  (341, 271107, 1),
  (341, 25347, 1),
  (341, 270603, 1),
  (341, 24843, 1),
  (341, 8971, 1),
  (597, 8451, 2),
  (597, 270595, 2),
  (597, 24835, 2),
  (597, 8963, 2),
  (597, 8459, 2),
  (597, 287499, 2),
  (341, 279047, 1),
  (341, 15, 1),
  (341, 262159, 1),
  (341, 16399, 1),
  (341, 527, 1),
  (597, 7, 2),
  (597, 15, 2)
]

theorem cover5Block38_ok : ∀ labs bits prev,
    (labs, bits, prev) ∈ cover5Block38 →
    coverUntil 7 keys7 3 5 labs bits prev = true := by
  intro labs bits prev h
  simp only [cover5Block38, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · cases h; exact cover5_2368
  · cases h; exact cover5_2369
  · cases h; exact cover5_2370
  · cases h; exact cover5_2371
  · cases h; exact cover5_2372
  · cases h; exact cover5_2373
  · cases h; exact cover5_2374
  · cases h; exact cover5_2375
  · cases h; exact cover5_2376
  · cases h; exact cover5_2377
  · cases h; exact cover5_2378
  · cases h; exact cover5_2379
  · cases h; exact cover5_2380
  · cases h; exact cover5_2381
  · cases h; exact cover5_2382
  · cases h; exact cover5_2383
  · cases h; exact cover5_2384
  · cases h; exact cover5_2385
  · cases h; exact cover5_2386
  · cases h; exact cover5_2387
  · cases h; exact cover5_2388
  · cases h; exact cover5_2389
  · cases h; exact cover5_2390
  · cases h; exact cover5_2391
  · cases h; exact cover5_2392
  · cases h; exact cover5_2393
  · cases h; exact cover5_2394
  · cases h; exact cover5_2395
  · cases h; exact cover5_2396
  · cases h; exact cover5_2397
  · cases h; exact cover5_2398
  · cases h; exact cover5_2399
  · cases h; exact cover5_2400
  · cases h; exact cover5_2401
  · cases h; exact cover5_2402
  · cases h; exact cover5_2403
  · cases h; exact cover5_2404
  · cases h; exact cover5_2405
  · cases h; exact cover5_2406
  · cases h; exact cover5_2407
  · cases h; exact cover5_2408
  · cases h; exact cover5_2409
  · cases h; exact cover5_2410
  · cases h; exact cover5_2411
  · cases h; exact cover5_2412
  · cases h; exact cover5_2413
  · cases h; exact cover5_2414
  · cases h; exact cover5_2415
  · cases h; exact cover5_2416
  · cases h; exact cover5_2417
  · cases h; exact cover5_2418
  · cases h; exact cover5_2419
  · cases h; exact cover5_2420
  · cases h; exact cover5_2421
  · cases h; exact cover5_2422
  · cases h; exact cover5_2423
  · cases h; exact cover5_2424
  · cases h; exact cover5_2425
  · cases h; exact cover5_2426
  · cases h; exact cover5_2427
  · cases h; exact cover5_2428
  · cases h; exact cover5_2429
  · cases h; exact cover5_2430
  · cases h; exact cover5_2431

def cover5Block39 : List (Nat × Nat × Nat) := [
  (597, 279055, 2),
  (341, 270855, 1),
  (341, 25095, 1),
  (341, 8207, 1),
  (341, 286735, 1),
  (597, 286727, 2),
  (597, 8711, 2),
  (341, 278791, 1),
  (341, 17159, 1),
  (341, 271, 1),
  (341, 262927, 1),
  (597, 16647, 2),
  (597, 262919, 2),
  (661, 262147, 2),
  (661, 16387, 2),
  (661, 515, 2),
  (661, 8195, 2),
  (661, 8707, 2),
  (661, 287243, 2),
  (661, 259, 2),
  (661, 16643, 2),
  (661, 279307, 2),
  (661, 262159, 2),
  (661, 16911, 2),
  (661, 286983, 2),
  (661, 271111, 2),
  (661, 8463, 2),
  (661, 25359, 2),
  (341, 131, 1),
  (341, 17035, 1),
  (341, 279179, 1),
  (597, 262275, 2),
  (597, 17027, 2),
  (597, 16523, 2),
  (597, 651, 2),
  (597, 17035, 2),
  (341, 24707, 1),
  (341, 270979, 1),
  (341, 270475, 1),
  (341, 25227, 1),
  (597, 270467, 2),
  (597, 8843, 2),
  (341, 278915, 1),
  (341, 899, 1),
  (341, 262539, 1),
  (341, 17291, 1),
  (597, 262531, 2),
  (597, 16779, 2),
  (341, 278663, 1),
  (341, 262791, 1),
  (341, 143, 1),
  (341, 17039, 1),
  (597, 262279, 2),
  (597, 17031, 2),
  (341, 8583, 1),
  (341, 270727, 1),
  (341, 24967, 1),
  (341, 9095, 1),
  (341, 8591, 1),
  (341, 287631, 1),
  (597, 8583, 2),
  (597, 287623, 2),
  (597, 287119, 2),
  (597, 271247, 2)
]

theorem cover5Block39_ok : ∀ labs bits prev,
    (labs, bits, prev) ∈ cover5Block39 →
    coverUntil 7 keys7 3 5 labs bits prev = true := by
  intro labs bits prev h
  simp only [cover5Block39, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · cases h; exact cover5_2432
  · cases h; exact cover5_2433
  · cases h; exact cover5_2434
  · cases h; exact cover5_2435
  · cases h; exact cover5_2436
  · cases h; exact cover5_2437
  · cases h; exact cover5_2438
  · cases h; exact cover5_2439
  · cases h; exact cover5_2440
  · cases h; exact cover5_2441
  · cases h; exact cover5_2442
  · cases h; exact cover5_2443
  · cases h; exact cover5_2444
  · cases h; exact cover5_2445
  · cases h; exact cover5_2446
  · cases h; exact cover5_2447
  · cases h; exact cover5_2448
  · cases h; exact cover5_2449
  · cases h; exact cover5_2450
  · cases h; exact cover5_2451
  · cases h; exact cover5_2452
  · cases h; exact cover5_2453
  · cases h; exact cover5_2454
  · cases h; exact cover5_2455
  · cases h; exact cover5_2456
  · cases h; exact cover5_2457
  · cases h; exact cover5_2458
  · cases h; exact cover5_2459
  · cases h; exact cover5_2460
  · cases h; exact cover5_2461
  · cases h; exact cover5_2462
  · cases h; exact cover5_2463
  · cases h; exact cover5_2464
  · cases h; exact cover5_2465
  · cases h; exact cover5_2466
  · cases h; exact cover5_2467
  · cases h; exact cover5_2468
  · cases h; exact cover5_2469
  · cases h; exact cover5_2470
  · cases h; exact cover5_2471
  · cases h; exact cover5_2472
  · cases h; exact cover5_2473
  · cases h; exact cover5_2474
  · cases h; exact cover5_2475
  · cases h; exact cover5_2476
  · cases h; exact cover5_2477
  · cases h; exact cover5_2478
  · cases h; exact cover5_2479
  · cases h; exact cover5_2480
  · cases h; exact cover5_2481
  · cases h; exact cover5_2482
  · cases h; exact cover5_2483
  · cases h; exact cover5_2484
  · cases h; exact cover5_2485
  · cases h; exact cover5_2486
  · cases h; exact cover5_2487
  · cases h; exact cover5_2488
  · cases h; exact cover5_2489
  · cases h; exact cover5_2490
  · cases h; exact cover5_2491
  · cases h; exact cover5_2492
  · cases h; exact cover5_2493
  · cases h; exact cover5_2494
  · cases h; exact cover5_2495

def cover5Block40 : List (Nat × Nat × Nat) := [
  (597, 25487, 2),
  (597, 287631, 2),
  (661, 131, 2),
  (661, 262275, 2),
  (661, 279179, 2),
  (661, 287115, 2),
  (661, 271243, 2),
  (661, 25483, 2),
  (661, 287367, 2),
  (661, 270991, 2),
  (661, 25231, 2),
  (661, 279431, 2),
  (661, 278927, 2),
  (661, 17295, 2),
  (661, 270727, 2),
  (661, 25479, 2),
  (661, 24975, 2),
  (661, 9103, 2),
  (661, 25487, 2),
  (677, 1, 2),
  (677, 262145, 2),
  (677, 16385, 2),
  (677, 513, 2),
  (677, 9, 2),
  (677, 279049, 2),
  (677, 8193, 2),
  (677, 286721, 2),
  (677, 287241, 2),
  (677, 257, 2),
  (677, 262913, 2),
  (677, 279305, 2),
  (677, 5, 2),
  (677, 262157, 2),
  (677, 279053, 2),
  (677, 270597, 2),
  (677, 286981, 2),
  (677, 271109, 2),
  (677, 270605, 2),
  (677, 25357, 2),
  (677, 129, 2),
  (677, 17025, 2),
  (677, 279177, 2),
  (677, 8577, 2),
  (677, 287617, 2),
  (677, 287625, 2),
  (677, 8845, 2),
  (677, 270989, 2),
  (677, 25229, 2),
  (677, 16781, 2),
  (677, 278925, 2),
  (677, 17293, 2),
  (677, 270725, 2),
  (677, 287621, 2),
  (677, 24973, 2),
  (677, 9101, 2),
  (677, 3, 2),
  (677, 16395, 2),
  (677, 279051, 2),
  (677, 8971, 2),
  (677, 271115, 2),
  (677, 25355, 2),
  (677, 8199, 2),
  (677, 286735, 2),
  (677, 287247, 2)
]

theorem cover5Block40_ok : ∀ labs bits prev,
    (labs, bits, prev) ∈ cover5Block40 →
    coverUntil 7 keys7 3 5 labs bits prev = true := by
  intro labs bits prev h
  simp only [cover5Block40, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · cases h; exact cover5_2496
  · cases h; exact cover5_2497
  · cases h; exact cover5_2498
  · cases h; exact cover5_2499
  · cases h; exact cover5_2500
  · cases h; exact cover5_2501
  · cases h; exact cover5_2502
  · cases h; exact cover5_2503
  · cases h; exact cover5_2504
  · cases h; exact cover5_2505
  · cases h; exact cover5_2506
  · cases h; exact cover5_2507
  · cases h; exact cover5_2508
  · cases h; exact cover5_2509
  · cases h; exact cover5_2510
  · cases h; exact cover5_2511
  · cases h; exact cover5_2512
  · cases h; exact cover5_2513
  · cases h; exact cover5_2514
  · cases h; exact cover5_2515
  · cases h; exact cover5_2516
  · cases h; exact cover5_2517
  · cases h; exact cover5_2518
  · cases h; exact cover5_2519
  · cases h; exact cover5_2520
  · cases h; exact cover5_2521
  · cases h; exact cover5_2522
  · cases h; exact cover5_2523
  · cases h; exact cover5_2524
  · cases h; exact cover5_2525
  · cases h; exact cover5_2526
  · cases h; exact cover5_2527
  · cases h; exact cover5_2528
  · cases h; exact cover5_2529
  · cases h; exact cover5_2530
  · cases h; exact cover5_2531
  · cases h; exact cover5_2532
  · cases h; exact cover5_2533
  · cases h; exact cover5_2534
  · cases h; exact cover5_2535
  · cases h; exact cover5_2536
  · cases h; exact cover5_2537
  · cases h; exact cover5_2538
  · cases h; exact cover5_2539
  · cases h; exact cover5_2540
  · cases h; exact cover5_2541
  · cases h; exact cover5_2542
  · cases h; exact cover5_2543
  · cases h; exact cover5_2544
  · cases h; exact cover5_2545
  · cases h; exact cover5_2546
  · cases h; exact cover5_2547
  · cases h; exact cover5_2548
  · cases h; exact cover5_2549
  · cases h; exact cover5_2550
  · cases h; exact cover5_2551
  · cases h; exact cover5_2552
  · cases h; exact cover5_2553
  · cases h; exact cover5_2554
  · cases h; exact cover5_2555
  · cases h; exact cover5_2556
  · cases h; exact cover5_2557
  · cases h; exact cover5_2558
  · cases h; exact cover5_2559

def cover5Block41 : List (Nat × Nat × Nat) := [
  (677, 17159, 2),
  (677, 279303, 2),
  (677, 17167, 2),
  (677, 270599, 2),
  (677, 25351, 2),
  (677, 286991, 2),
  (677, 8975, 2),
  (677, 24707, 2),
  (677, 286851, 2),
  (677, 25219, 2),
  (677, 24715, 2),
  (677, 270987, 2),
  (677, 262539, 2),
  (677, 278923, 2),
  (677, 263051, 2),
  (677, 24963, 2),
  (677, 287619, 2),
  (677, 270731, 2),
  (677, 9099, 2),
  (677, 262791, 2),
  (677, 279175, 2),
  (677, 262799, 2),
  (677, 24711, 2),
  (677, 270983, 2),
  (677, 286863, 2),
  (677, 8847, 2),
  (677, 278919, 2),
  (677, 263047, 2),
  (677, 17287, 2),
  (677, 262543, 2),
  (677, 16783, 2),
  (677, 911, 2),
  (681, 0, 2),
  (681, 8, 2),
  (681, 279048, 2),
  (681, 286720, 2),
  (681, 8704, 2),
  (681, 16640, 2),
  (681, 262912, 2),
  (681, 4, 2),
  (681, 16908, 2),
  (681, 279052, 2),
  (681, 270596, 2),
  (681, 8460, 2),
  (681, 270604, 2),
  (681, 262272, 2),
  (681, 17024, 2),
  (681, 8576, 2),
  (681, 287616, 2),
  (681, 287112, 2),
  (681, 271240, 2),
  (681, 25480, 2),
  (681, 287624, 2),
  (681, 287364, 2),
  (681, 8844, 2),
  (681, 279428, 2),
  (681, 16780, 2),
  (681, 25476, 2),
  (681, 287620, 2),
  (681, 25484, 2),
  (681, 2, 2),
  (681, 262666, 2),
  (681, 279050, 2),
  (681, 287490, 2)
]

theorem cover5Block41_ok : ∀ labs bits prev,
    (labs, bits, prev) ∈ cover5Block41 →
    coverUntil 7 keys7 3 5 labs bits prev = true := by
  intro labs bits prev h
  simp only [cover5Block41, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · cases h; exact cover5_2560
  · cases h; exact cover5_2561
  · cases h; exact cover5_2562
  · cases h; exact cover5_2563
  · cases h; exact cover5_2564
  · cases h; exact cover5_2565
  · cases h; exact cover5_2566
  · cases h; exact cover5_2567
  · cases h; exact cover5_2568
  · cases h; exact cover5_2569
  · cases h; exact cover5_2570
  · cases h; exact cover5_2571
  · cases h; exact cover5_2572
  · cases h; exact cover5_2573
  · cases h; exact cover5_2574
  · cases h; exact cover5_2575
  · cases h; exact cover5_2576
  · cases h; exact cover5_2577
  · cases h; exact cover5_2578
  · cases h; exact cover5_2579
  · cases h; exact cover5_2580
  · cases h; exact cover5_2581
  · cases h; exact cover5_2582
  · cases h; exact cover5_2583
  · cases h; exact cover5_2584
  · cases h; exact cover5_2585
  · cases h; exact cover5_2586
  · cases h; exact cover5_2587
  · cases h; exact cover5_2588
  · cases h; exact cover5_2589
  · cases h; exact cover5_2590
  · cases h; exact cover5_2591
  · cases h; exact cover5_2592
  · cases h; exact cover5_2593
  · cases h; exact cover5_2594
  · cases h; exact cover5_2595
  · cases h; exact cover5_2596
  · cases h; exact cover5_2597
  · cases h; exact cover5_2598
  · cases h; exact cover5_2599
  · cases h; exact cover5_2600
  · cases h; exact cover5_2601
  · cases h; exact cover5_2602
  · cases h; exact cover5_2603
  · cases h; exact cover5_2604
  · cases h; exact cover5_2605
  · cases h; exact cover5_2606
  · cases h; exact cover5_2607
  · cases h; exact cover5_2608
  · cases h; exact cover5_2609
  · cases h; exact cover5_2610
  · cases h; exact cover5_2611
  · cases h; exact cover5_2612
  · cases h; exact cover5_2613
  · cases h; exact cover5_2614
  · cases h; exact cover5_2615
  · cases h; exact cover5_2616
  · cases h; exact cover5_2617
  · cases h; exact cover5_2618
  · cases h; exact cover5_2619
  · cases h; exact cover5_2620
  · cases h; exact cover5_2621
  · cases h; exact cover5_2622
  · cases h; exact cover5_2623

def cover5Block42 : List (Nat × Nat × Nat) := [
  (681, 8970, 2),
  (681, 286734, 2),
  (681, 8718, 2),
  (681, 262406, 2),
  (681, 17158, 2),
  (681, 16654, 2),
  (681, 782, 2),
  (681, 17166, 2),
  (681, 270598, 2),
  (681, 8974, 2),
  (681, 24706, 2),
  (681, 8330, 2),
  (681, 24714, 2),
  (681, 279426, 2),
  (681, 262538, 2),
  (681, 271234, 2),
  (681, 287618, 2),
  (681, 271242, 2),
  (681, 16518, 2),
  (681, 262790, 2),
  (681, 262286, 2),
  (681, 654, 2),
  (681, 262798, 2),
  (681, 24710, 2),
  (681, 8846, 2),
  (681, 279430, 2),
  (681, 398, 2),
  (681, 262542, 2),
  (681, 16782, 2),
  (681, 910, 2),
  (681, 1, 2),
  (681, 278537, 2),
  (681, 279049, 2),
  (681, 287489, 2),
  (681, 24841, 2),
  (681, 270341, 2),
  (681, 25093, 2),
  (681, 24589, 2),
  (681, 8717, 2),
  (681, 25101, 2),
  (681, 16653, 2),
  (681, 262925, 2),
  (681, 270597, 2),
  (681, 24845, 2),
  (681, 287361, 2),
  (681, 270473, 2),
  (681, 897, 2),
  (681, 393, 2),
  (681, 905, 2),
  (681, 287105, 2),
  (681, 287617, 2),
  (681, 287113, 2),
  (681, 278661, 2),
  (681, 645, 2),
  (681, 262285, 2),
  (681, 16525, 2),
  (681, 278669, 2),
  (681, 287365, 2),
  (681, 8333, 2),
  (681, 270477, 2),
  (681, 24717, 2),
  (681, 8845, 2),
  (681, 901, 2),
  (681, 16781, 2)
]

theorem cover5Block42_ok : ∀ labs bits prev,
    (labs, bits, prev) ∈ cover5Block42 →
    coverUntil 7 keys7 3 5 labs bits prev = true := by
  intro labs bits prev h
  simp only [cover5Block42, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · cases h; exact cover5_2624
  · cases h; exact cover5_2625
  · cases h; exact cover5_2626
  · cases h; exact cover5_2627
  · cases h; exact cover5_2628
  · cases h; exact cover5_2629
  · cases h; exact cover5_2630
  · cases h; exact cover5_2631
  · cases h; exact cover5_2632
  · cases h; exact cover5_2633
  · cases h; exact cover5_2634
  · cases h; exact cover5_2635
  · cases h; exact cover5_2636
  · cases h; exact cover5_2637
  · cases h; exact cover5_2638
  · cases h; exact cover5_2639
  · cases h; exact cover5_2640
  · cases h; exact cover5_2641
  · cases h; exact cover5_2642
  · cases h; exact cover5_2643
  · cases h; exact cover5_2644
  · cases h; exact cover5_2645
  · cases h; exact cover5_2646
  · cases h; exact cover5_2647
  · cases h; exact cover5_2648
  · cases h; exact cover5_2649
  · cases h; exact cover5_2650
  · cases h; exact cover5_2651
  · cases h; exact cover5_2652
  · cases h; exact cover5_2653
  · cases h; exact cover5_2654
  · cases h; exact cover5_2655
  · cases h; exact cover5_2656
  · cases h; exact cover5_2657
  · cases h; exact cover5_2658
  · cases h; exact cover5_2659
  · cases h; exact cover5_2660
  · cases h; exact cover5_2661
  · cases h; exact cover5_2662
  · cases h; exact cover5_2663
  · cases h; exact cover5_2664
  · cases h; exact cover5_2665
  · cases h; exact cover5_2666
  · cases h; exact cover5_2667
  · cases h; exact cover5_2668
  · cases h; exact cover5_2669
  · cases h; exact cover5_2670
  · cases h; exact cover5_2671
  · cases h; exact cover5_2672
  · cases h; exact cover5_2673
  · cases h; exact cover5_2674
  · cases h; exact cover5_2675
  · cases h; exact cover5_2676
  · cases h; exact cover5_2677
  · cases h; exact cover5_2678
  · cases h; exact cover5_2679
  · cases h; exact cover5_2680
  · cases h; exact cover5_2681
  · cases h; exact cover5_2682
  · cases h; exact cover5_2683
  · cases h; exact cover5_2684
  · cases h; exact cover5_2685
  · cases h; exact cover5_2686
  · cases h; exact cover5_2687

def cover5Block43 : List (Nat × Nat × Nat) := [
  (681, 24579, 2),
  (681, 270851, 2),
  (681, 270347, 2),
  (681, 8715, 2),
  (681, 270859, 2),
  (681, 278787, 2),
  (681, 771, 2),
  (681, 262411, 2),
  (681, 16651, 2),
  (681, 278795, 2),
  (681, 287491, 2),
  (681, 8459, 2),
  (681, 270603, 2),
  (681, 24843, 2),
  (681, 8971, 2),
  (681, 278535, 2),
  (681, 262663, 2),
  (681, 16903, 2),
  (681, 279047, 2),
  (681, 15, 2),
  (681, 8711, 2),
  (681, 270855, 2),
  (681, 25095, 2),
  (681, 286735, 2),
  (681, 8719, 2),
  (681, 16647, 2),
  (681, 278791, 2),
  (681, 17159, 2),
  (681, 16655, 2),
  (681, 262927, 2),
  (681, 262283, 2),
  (681, 17035, 2),
  (681, 24707, 2),
  (681, 270475, 2),
  (681, 899, 2),
  (681, 262539, 2),
  (681, 262279, 2),
  (681, 278663, 2),
  (681, 262791, 2),
  (681, 262287, 2),
  (681, 17039, 2),
  (681, 8583, 2),
  (681, 8591, 2),
  (681, 287631, 2),
  (682, 0, 2),
  (682, 279040, 2),
  (682, 278536, 2),
  (682, 262664, 2),
  (682, 16904, 2),
  (682, 279048, 2),
  (682, 270592, 2),
  (682, 287488, 2),
  (682, 24840, 2),
  (682, 8968, 2),
  (682, 270340, 2),
  (682, 25092, 2),
  (682, 286732, 2),
  (682, 8716, 2),
  (682, 262404, 2),
  (682, 17156, 2),
  (682, 16652, 2),
  (682, 262924, 2),
  (682, 8452, 2),
  (682, 270596, 2)
]

theorem cover5Block43_ok : ∀ labs bits prev,
    (labs, bits, prev) ∈ cover5Block43 →
    coverUntil 7 keys7 3 5 labs bits prev = true := by
  intro labs bits prev h
  simp only [cover5Block43, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · cases h; exact cover5_2688
  · cases h; exact cover5_2689
  · cases h; exact cover5_2690
  · cases h; exact cover5_2691
  · cases h; exact cover5_2692
  · cases h; exact cover5_2693
  · cases h; exact cover5_2694
  · cases h; exact cover5_2695
  · cases h; exact cover5_2696
  · cases h; exact cover5_2697
  · cases h; exact cover5_2698
  · cases h; exact cover5_2699
  · cases h; exact cover5_2700
  · cases h; exact cover5_2701
  · cases h; exact cover5_2702
  · cases h; exact cover5_2703
  · cases h; exact cover5_2704
  · cases h; exact cover5_2705
  · cases h; exact cover5_2706
  · cases h; exact cover5_2707
  · cases h; exact cover5_2708
  · cases h; exact cover5_2709
  · cases h; exact cover5_2710
  · cases h; exact cover5_2711
  · cases h; exact cover5_2712
  · cases h; exact cover5_2713
  · cases h; exact cover5_2714
  · cases h; exact cover5_2715
  · cases h; exact cover5_2716
  · cases h; exact cover5_2717
  · cases h; exact cover5_2718
  · cases h; exact cover5_2719
  · cases h; exact cover5_2720
  · cases h; exact cover5_2721
  · cases h; exact cover5_2722
  · cases h; exact cover5_2723
  · cases h; exact cover5_2724
  · cases h; exact cover5_2725
  · cases h; exact cover5_2726
  · cases h; exact cover5_2727
  · cases h; exact cover5_2728
  · cases h; exact cover5_2729
  · cases h; exact cover5_2730
  · cases h; exact cover5_2731
  · cases h; exact cover5_2732
  · cases h; exact cover5_2733
  · cases h; exact cover5_2734
  · cases h; exact cover5_2735
  · cases h; exact cover5_2736
  · cases h; exact cover5_2737
  · cases h; exact cover5_2738
  · cases h; exact cover5_2739
  · cases h; exact cover5_2740
  · cases h; exact cover5_2741
  · cases h; exact cover5_2742
  · cases h; exact cover5_2743
  · cases h; exact cover5_2744
  · cases h; exact cover5_2745
  · cases h; exact cover5_2746
  · cases h; exact cover5_2747
  · cases h; exact cover5_2748
  · cases h; exact cover5_2749
  · cases h; exact cover5_2750
  · cases h; exact cover5_2751

def cover5Block44 : List (Nat × Nat × Nat) := [
  (682, 287500, 2),
  (682, 24704, 2),
  (682, 287360, 2),
  (682, 270472, 2),
  (682, 8840, 2),
  (682, 896, 2),
  (682, 279424, 2),
  (682, 262536, 2),
  (682, 16776, 2),
  (682, 287104, 2),
  (682, 271232, 2),
  (682, 25472, 2),
  (682, 287616, 2),
  (682, 8584, 2),
  (682, 278660, 2),
  (682, 262788, 2),
  (682, 17028, 2),
  (682, 262284, 2),
  (682, 16524, 2),
  (682, 652, 2),
  (682, 8836, 2),
  (682, 8332, 2),
  (682, 8844, 2),
  (682, 16772, 2),
  (682, 396, 2),
  (682, 16780, 2),
  (682, 24578, 2),
  (682, 270850, 2),
  (682, 286730, 2),
  (682, 8714, 2),
  (682, 278786, 2),
  (682, 262914, 2),
  (682, 17154, 2),
  (682, 262410, 2),
  (682, 16650, 2),
  (682, 778, 2),
  (682, 8962, 2),
  (682, 8458, 2),
  (682, 8970, 2),
  (682, 262662, 2),
  (682, 16902, 2),
  (682, 14, 2),
  (682, 278542, 2),
  (682, 286726, 2),
  (682, 8710, 2),
  (682, 270350, 2),
  (682, 24590, 2),
  (682, 286734, 2),
  (682, 16646, 2),
  (682, 774, 2),
  (682, 17158, 2),
  (682, 16514, 2),
  (682, 262786, 2),
  (682, 262282, 2),
  (682, 17034, 2),
  (682, 8322, 2),
  (682, 24706, 2),
  (682, 287370, 2),
  (682, 262530, 2),
  (682, 394, 2),
  (682, 262538, 2),
  (682, 262278, 2),
  (682, 646, 2),
  (682, 262790, 2)
]

theorem cover5Block44_ok : ∀ labs bits prev,
    (labs, bits, prev) ∈ cover5Block44 →
    coverUntil 7 keys7 3 5 labs bits prev = true := by
  intro labs bits prev h
  simp only [cover5Block44, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · cases h; exact cover5_2752
  · cases h; exact cover5_2753
  · cases h; exact cover5_2754
  · cases h; exact cover5_2755
  · cases h; exact cover5_2756
  · cases h; exact cover5_2757
  · cases h; exact cover5_2758
  · cases h; exact cover5_2759
  · cases h; exact cover5_2760
  · cases h; exact cover5_2761
  · cases h; exact cover5_2762
  · cases h; exact cover5_2763
  · cases h; exact cover5_2764
  · cases h; exact cover5_2765
  · cases h; exact cover5_2766
  · cases h; exact cover5_2767
  · cases h; exact cover5_2768
  · cases h; exact cover5_2769
  · cases h; exact cover5_2770
  · cases h; exact cover5_2771
  · cases h; exact cover5_2772
  · cases h; exact cover5_2773
  · cases h; exact cover5_2774
  · cases h; exact cover5_2775
  · cases h; exact cover5_2776
  · cases h; exact cover5_2777
  · cases h; exact cover5_2778
  · cases h; exact cover5_2779
  · cases h; exact cover5_2780
  · cases h; exact cover5_2781
  · cases h; exact cover5_2782
  · cases h; exact cover5_2783
  · cases h; exact cover5_2784
  · cases h; exact cover5_2785
  · cases h; exact cover5_2786
  · cases h; exact cover5_2787
  · cases h; exact cover5_2788
  · cases h; exact cover5_2789
  · cases h; exact cover5_2790
  · cases h; exact cover5_2791
  · cases h; exact cover5_2792
  · cases h; exact cover5_2793
  · cases h; exact cover5_2794
  · cases h; exact cover5_2795
  · cases h; exact cover5_2796
  · cases h; exact cover5_2797
  · cases h; exact cover5_2798
  · cases h; exact cover5_2799
  · cases h; exact cover5_2800
  · cases h; exact cover5_2801
  · cases h; exact cover5_2802
  · cases h; exact cover5_2803
  · cases h; exact cover5_2804
  · cases h; exact cover5_2805
  · cases h; exact cover5_2806
  · cases h; exact cover5_2807
  · cases h; exact cover5_2808
  · cases h; exact cover5_2809
  · cases h; exact cover5_2810
  · cases h; exact cover5_2811
  · cases h; exact cover5_2812
  · cases h; exact cover5_2813
  · cases h; exact cover5_2814
  · cases h; exact cover5_2815

def cover5Block45 : List (Nat × Nat × Nat) := [
  (682, 8582, 2),
  (682, 287110, 2),
  (682, 287630, 2),
  (682, 286721, 2),
  (682, 270849, 2),
  (682, 25089, 2),
  (682, 270345, 2),
  (682, 24585, 2),
  (682, 8713, 2),
  (682, 278785, 2),
  (682, 769, 2),
  (682, 16649, 2),
  (682, 262921, 2),
  (682, 24833, 2),
  (682, 8457, 2),
  (682, 24841, 2),
  (682, 278533, 2),
  (682, 16901, 2),
  (682, 13, 2),
  (682, 262669, 2),
  (682, 24581, 2),
  (682, 8709, 2),
  (682, 25093, 2),
  (682, 16645, 2),
  (682, 262917, 2),
  (682, 262413, 2),
  (682, 781, 2),
  (682, 262925, 2),
  (682, 278657, 2),
  (682, 641, 2),
  (682, 262281, 2),
  (682, 17033, 2),
  (682, 270465, 2),
  (682, 8329, 2),
  (682, 270473, 2),
  (682, 385, 2),
  (682, 897, 2),
  (682, 279433, 2),
  (682, 262277, 2),
  (682, 16517, 2),
  (682, 278661, 2),
  (682, 8581, 2),
  (682, 271237, 2),
  (682, 287629, 2),
  (682, 278531, 2),
  (682, 262659, 2),
  (682, 11, 2),
  (682, 16907, 2),
  (682, 270339, 2),
  (682, 8707, 2),
  (682, 270851, 2),
  (682, 262403, 2),
  (682, 16643, 2),
  (682, 278787, 2),
  (682, 7, 2),
  (682, 15, 2),
  (682, 279055, 2),
  (682, 8455, 2),
  (682, 270607, 2),
  (682, 287503, 2),
  (682, 262275, 2),
  (682, 17027, 2),
  (682, 16523, 2),
  (682, 651, 2)
]

theorem cover5Block45_ok : ∀ labs bits prev,
    (labs, bits, prev) ∈ cover5Block45 →
    coverUntil 7 keys7 3 5 labs bits prev = true := by
  intro labs bits prev h
  simp only [cover5Block45, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · cases h; exact cover5_2816
  · cases h; exact cover5_2817
  · cases h; exact cover5_2818
  · cases h; exact cover5_2819
  · cases h; exact cover5_2820
  · cases h; exact cover5_2821
  · cases h; exact cover5_2822
  · cases h; exact cover5_2823
  · cases h; exact cover5_2824
  · cases h; exact cover5_2825
  · cases h; exact cover5_2826
  · cases h; exact cover5_2827
  · cases h; exact cover5_2828
  · cases h; exact cover5_2829
  · cases h; exact cover5_2830
  · cases h; exact cover5_2831
  · cases h; exact cover5_2832
  · cases h; exact cover5_2833
  · cases h; exact cover5_2834
  · cases h; exact cover5_2835
  · cases h; exact cover5_2836
  · cases h; exact cover5_2837
  · cases h; exact cover5_2838
  · cases h; exact cover5_2839
  · cases h; exact cover5_2840
  · cases h; exact cover5_2841
  · cases h; exact cover5_2842
  · cases h; exact cover5_2843
  · cases h; exact cover5_2844
  · cases h; exact cover5_2845
  · cases h; exact cover5_2846
  · cases h; exact cover5_2847
  · cases h; exact cover5_2848
  · cases h; exact cover5_2849
  · cases h; exact cover5_2850
  · cases h; exact cover5_2851
  · cases h; exact cover5_2852
  · cases h; exact cover5_2853
  · cases h; exact cover5_2854
  · cases h; exact cover5_2855
  · cases h; exact cover5_2856
  · cases h; exact cover5_2857
  · cases h; exact cover5_2858
  · cases h; exact cover5_2859
  · cases h; exact cover5_2860
  · cases h; exact cover5_2861
  · cases h; exact cover5_2862
  · cases h; exact cover5_2863
  · cases h; exact cover5_2864
  · cases h; exact cover5_2865
  · cases h; exact cover5_2866
  · cases h; exact cover5_2867
  · cases h; exact cover5_2868
  · cases h; exact cover5_2869
  · cases h; exact cover5_2870
  · cases h; exact cover5_2871
  · cases h; exact cover5_2872
  · cases h; exact cover5_2873
  · cases h; exact cover5_2874
  · cases h; exact cover5_2875
  · cases h; exact cover5_2876
  · cases h; exact cover5_2877
  · cases h; exact cover5_2878
  · cases h; exact cover5_2879

def cover5Block46 : List (Nat × Nat × Nat) := [
  (682, 17035, 2),
  (682, 8579, 2),
  (682, 25475, 2),
  (682, 287627, 2),
  (682, 8327, 2),
  (682, 24719, 2),
  (682, 287375, 2),
  (682, 391, 2),
  (682, 911, 2),
  (682, 279439, 2),
  (682, 8583, 2),
  (682, 287623, 2),
  (682, 287119, 2),
  (682, 271247, 2),
  (682, 25487, 2),
  (682, 287631, 2)
]

theorem cover5Block46_ok : ∀ labs bits prev,
    (labs, bits, prev) ∈ cover5Block46 →
    coverUntil 7 keys7 3 5 labs bits prev = true := by
  intro labs bits prev h
  simp only [cover5Block46, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · cases h; exact cover5_2880
  · cases h; exact cover5_2881
  · cases h; exact cover5_2882
  · cases h; exact cover5_2883
  · cases h; exact cover5_2884
  · cases h; exact cover5_2885
  · cases h; exact cover5_2886
  · cases h; exact cover5_2887
  · cases h; exact cover5_2888
  · cases h; exact cover5_2889
  · cases h; exact cover5_2890
  · cases h; exact cover5_2891
  · cases h; exact cover5_2892
  · cases h; exact cover5_2893
  · cases h; exact cover5_2894
  · cases h; exact cover5_2895

def cover5States : List (Nat × Nat × Nat) :=
  cover5Block01 ++ cover5Block02 ++ cover5Block03 ++ cover5Block04 ++ cover5Block05 ++ cover5Block06 ++ cover5Block07 ++ cover5Block08 ++ cover5Block09 ++ cover5Block10 ++ cover5Block11 ++ cover5Block12 ++ cover5Block13 ++ cover5Block14 ++ cover5Block15 ++ cover5Block16 ++ cover5Block17 ++ cover5Block18 ++ cover5Block19 ++ cover5Block20 ++ cover5Block21 ++ cover5Block22 ++ cover5Block23 ++ cover5Block24 ++ cover5Block25 ++ cover5Block26 ++ cover5Block27 ++ cover5Block28 ++ cover5Block29 ++ cover5Block30 ++ cover5Block31 ++ cover5Block32 ++ cover5Block33 ++ cover5Block34 ++ cover5Block35 ++ cover5Block36 ++ cover5Block37 ++ cover5Block38 ++ cover5Block39 ++ cover5Block40 ++ cover5Block41 ++ cover5Block42 ++ cover5Block43 ++ cover5Block44 ++ cover5Block45 ++ cover5Block46

theorem cover5States_ok : ∀ labs bits prev,
    (labs, bits, prev) ∈ cover5States →
    coverUntil 7 keys7 3 5 labs bits prev = true := by
  intro labs bits prev h
  simp only [cover5States] at h
  rw [List.mem_append] at h
  rcases h with h | h
  swap
  · exact cover5Block46_ok labs bits prev h
  rw [List.mem_append] at h
  rcases h with h | h
  swap
  · exact cover5Block45_ok labs bits prev h
  rw [List.mem_append] at h
  rcases h with h | h
  swap
  · exact cover5Block44_ok labs bits prev h
  rw [List.mem_append] at h
  rcases h with h | h
  swap
  · exact cover5Block43_ok labs bits prev h
  rw [List.mem_append] at h
  rcases h with h | h
  swap
  · exact cover5Block42_ok labs bits prev h
  rw [List.mem_append] at h
  rcases h with h | h
  swap
  · exact cover5Block41_ok labs bits prev h
  rw [List.mem_append] at h
  rcases h with h | h
  swap
  · exact cover5Block40_ok labs bits prev h
  rw [List.mem_append] at h
  rcases h with h | h
  swap
  · exact cover5Block39_ok labs bits prev h
  rw [List.mem_append] at h
  rcases h with h | h
  swap
  · exact cover5Block38_ok labs bits prev h
  rw [List.mem_append] at h
  rcases h with h | h
  swap
  · exact cover5Block37_ok labs bits prev h
  rw [List.mem_append] at h
  rcases h with h | h
  swap
  · exact cover5Block36_ok labs bits prev h
  rw [List.mem_append] at h
  rcases h with h | h
  swap
  · exact cover5Block35_ok labs bits prev h
  rw [List.mem_append] at h
  rcases h with h | h
  swap
  · exact cover5Block34_ok labs bits prev h
  rw [List.mem_append] at h
  rcases h with h | h
  swap
  · exact cover5Block33_ok labs bits prev h
  rw [List.mem_append] at h
  rcases h with h | h
  swap
  · exact cover5Block32_ok labs bits prev h
  rw [List.mem_append] at h
  rcases h with h | h
  swap
  · exact cover5Block31_ok labs bits prev h
  rw [List.mem_append] at h
  rcases h with h | h
  swap
  · exact cover5Block30_ok labs bits prev h
  rw [List.mem_append] at h
  rcases h with h | h
  swap
  · exact cover5Block29_ok labs bits prev h
  rw [List.mem_append] at h
  rcases h with h | h
  swap
  · exact cover5Block28_ok labs bits prev h
  rw [List.mem_append] at h
  rcases h with h | h
  swap
  · exact cover5Block27_ok labs bits prev h
  rw [List.mem_append] at h
  rcases h with h | h
  swap
  · exact cover5Block26_ok labs bits prev h
  rw [List.mem_append] at h
  rcases h with h | h
  swap
  · exact cover5Block25_ok labs bits prev h
  rw [List.mem_append] at h
  rcases h with h | h
  swap
  · exact cover5Block24_ok labs bits prev h
  rw [List.mem_append] at h
  rcases h with h | h
  swap
  · exact cover5Block23_ok labs bits prev h
  rw [List.mem_append] at h
  rcases h with h | h
  swap
  · exact cover5Block22_ok labs bits prev h
  rw [List.mem_append] at h
  rcases h with h | h
  swap
  · exact cover5Block21_ok labs bits prev h
  rw [List.mem_append] at h
  rcases h with h | h
  swap
  · exact cover5Block20_ok labs bits prev h
  rw [List.mem_append] at h
  rcases h with h | h
  swap
  · exact cover5Block19_ok labs bits prev h
  rw [List.mem_append] at h
  rcases h with h | h
  swap
  · exact cover5Block18_ok labs bits prev h
  rw [List.mem_append] at h
  rcases h with h | h
  swap
  · exact cover5Block17_ok labs bits prev h
  rw [List.mem_append] at h
  rcases h with h | h
  swap
  · exact cover5Block16_ok labs bits prev h
  rw [List.mem_append] at h
  rcases h with h | h
  swap
  · exact cover5Block15_ok labs bits prev h
  rw [List.mem_append] at h
  rcases h with h | h
  swap
  · exact cover5Block14_ok labs bits prev h
  rw [List.mem_append] at h
  rcases h with h | h
  swap
  · exact cover5Block13_ok labs bits prev h
  rw [List.mem_append] at h
  rcases h with h | h
  swap
  · exact cover5Block12_ok labs bits prev h
  rw [List.mem_append] at h
  rcases h with h | h
  swap
  · exact cover5Block11_ok labs bits prev h
  rw [List.mem_append] at h
  rcases h with h | h
  swap
  · exact cover5Block10_ok labs bits prev h
  rw [List.mem_append] at h
  rcases h with h | h
  swap
  · exact cover5Block09_ok labs bits prev h
  rw [List.mem_append] at h
  rcases h with h | h
  swap
  · exact cover5Block08_ok labs bits prev h
  rw [List.mem_append] at h
  rcases h with h | h
  swap
  · exact cover5Block07_ok labs bits prev h
  rw [List.mem_append] at h
  rcases h with h | h
  swap
  · exact cover5Block06_ok labs bits prev h
  rw [List.mem_append] at h
  rcases h with h | h
  swap
  · exact cover5Block05_ok labs bits prev h
  rw [List.mem_append] at h
  rcases h with h | h
  swap
  · exact cover5Block04_ok labs bits prev h
  rw [List.mem_append] at h
  rcases h with h | h
  swap
  · exact cover5Block03_ok labs bits prev h
  rw [List.mem_append] at h
  rcases h with h | h
  swap
  · exact cover5Block02_ok labs bits prev h
  exact cover5Block01_ok labs bits prev h

end Mod6Statements.CutM6Exact
