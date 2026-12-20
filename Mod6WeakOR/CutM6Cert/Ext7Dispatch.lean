import Mod6WeakOR.CutM6Cert.Ext7_01
import Mod6WeakOR.CutM6Cert.Ext7_02
import Mod6WeakOR.CutM6Cert.Ext7_03
import Mod6WeakOR.CutM6Cert.Ext7_04
import Mod6WeakOR.CutM6Cert.Ext7_05
import Mod6WeakOR.CutM6Cert.Ext7_06
import Mod6WeakOR.CutM6Cert.Ext7_07
import Mod6WeakOR.CutM6Cert.Ext7_08
import Mod6WeakOR.CutM6Cert.Ext7_09
import Mod6WeakOR.CutM6Cert.Ext7_10
import Mod6WeakOR.CutM6Cert.Ext7_11
import Mod6WeakOR.CutM6Cert.Ext7_12
import Mod6WeakOR.CutM6Cert.Ext7_13
import Mod6WeakOR.CutM6Cert.Ext7_14
import Mod6WeakOR.CutM6Cert.Ext7_15

set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

namespace Mod6Statements.CutM6Exact

def ext7Block01 : List (Nat × Nat × Nat) := [
  (10880, 38797312, 2),
  (10880, 13631488, 2),
  (10880, 42467328, 2),
  (10880, 9961472, 2),
  (10880, 13107200, 2),
  (10880, 5767168, 2),
  (10880, 42205184, 2),
  (10880, 34865152, 2),
  (10880, 38010880, 2),
  (10880, 5505024, 2),
  (10880, 34340864, 2),
  (10880, 9175040, 2)
]

theorem ext7Block01_ok : ∀ labs bits prev,
    (labs, bits, prev) ∈ ext7Block01 →
    extendB8 labs bits prev = false := by
  intro labs bits prev h
  simp only [ext7Block01, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h
  · cases h; exact ext7_0
  · cases h; exact ext7_1
  · cases h; exact ext7_2
  · cases h; exact ext7_3
  · cases h; exact ext7_4
  · cases h; exact ext7_5
  · cases h; exact ext7_6
  · cases h; exact ext7_7
  · cases h; exact ext7_8
  · cases h; exact ext7_9
  · cases h; exact ext7_10
  · cases h; exact ext7_11

def ext7Block02 : List (Nat × Nat × Nat) := [
  (10912, 5603328, 2),
  (10912, 9273344, 2),
  (10912, 5849088, 2),
  (10912, 10010624, 2),
  (10912, 34422784, 2),
  (10912, 34914304, 2),
  (10912, 13180928, 2),
  (10912, 13672448, 2),
  (10912, 38084608, 2),
  (10912, 42246144, 2),
  (10912, 38821888, 2),
  (10912, 42491904, 2)
]

theorem ext7Block02_ok : ∀ labs bits prev,
    (labs, bits, prev) ∈ ext7Block02 →
    extendB8 labs bits prev = false := by
  intro labs bits prev h
  simp only [ext7Block02, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h
  · cases h; exact ext7_12
  · cases h; exact ext7_13
  · cases h; exact ext7_14
  · cases h; exact ext7_15
  · cases h; exact ext7_16
  · cases h; exact ext7_17
  · cases h; exact ext7_18
  · cases h; exact ext7_19
  · cases h; exact ext7_20
  · cases h; exact ext7_21
  · cases h; exact ext7_22
  · cases h; exact ext7_23

def ext7Block03 : List (Nat × Nat × Nat) := [
  (5440, 38924223, 1),
  (5440, 13758399, 1),
  (5440, 42594239, 1),
  (5440, 10088383, 1),
  (5440, 13234111, 1),
  (5440, 5894079, 1),
  (5440, 42332095, 1),
  (5440, 34992063, 1),
  (5440, 38137791, 1),
  (5440, 5631935, 1),
  (5440, 34467775, 1),
  (5440, 9301951, 1)
]

theorem ext7Block03_ok : ∀ labs bits prev,
    (labs, bits, prev) ∈ ext7Block03 →
    extendB8 labs bits prev = false := by
  intro labs bits prev h
  simp only [ext7Block03, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h
  · cases h; exact ext7_24
  · cases h; exact ext7_25
  · cases h; exact ext7_26
  · cases h; exact ext7_27
  · cases h; exact ext7_28
  · cases h; exact ext7_29
  · cases h; exact ext7_30
  · cases h; exact ext7_31
  · cases h; exact ext7_32
  · cases h; exact ext7_33
  · cases h; exact ext7_34
  · cases h; exact ext7_35

def ext7Block04 : List (Nat × Nat × Nat) := [
  (5456, 5607359, 1),
  (5456, 9277375, 1),
  (5456, 5853119, 1),
  (5456, 10014655, 1),
  (5456, 34426815, 1),
  (5456, 34918335, 1),
  (5456, 13184959, 1),
  (5456, 13676479, 1),
  (5456, 38088639, 1),
  (5456, 42250175, 1),
  (5456, 38825919, 1),
  (5456, 42495935, 1)
]

theorem ext7Block04_ok : ∀ labs bits prev,
    (labs, bits, prev) ∈ ext7Block04 →
    extendB8 labs bits prev = false := by
  intro labs bits prev h
  simp only [ext7Block04, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h
  · cases h; exact ext7_36
  · cases h; exact ext7_37
  · cases h; exact ext7_38
  · cases h; exact ext7_39
  · cases h; exact ext7_40
  · cases h; exact ext7_41
  · cases h; exact ext7_42
  · cases h; exact ext7_43
  · cases h; exact ext7_44
  · cases h; exact ext7_45
  · cases h; exact ext7_46
  · cases h; exact ext7_47

def ext7Block05 : List (Nat × Nat × Nat) := [
  (5461, 14257200, 1),
  (9557, 38306832, 2),
  (9557, 47811632, 2),
  (10581, 33554432, 2),
  (10581, 9504800, 2),
  (10581, 4752400, 2),
  (10581, 47811632, 2),
  (5461, 39143976, 1),
  (9557, 12861960, 2),
  (9557, 47532584, 2),
  (5461, 42780184, 1),
  (9557, 43896376, 2)
]

theorem ext7Block05_ok : ∀ labs bits prev,
    (labs, bits, prev) ∈ ext7Block05 →
    extendB8 labs bits prev = false := by
  intro labs bits prev h
  simp only [ext7Block05, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h
  · cases h; exact ext7_48
  · cases h; exact ext7_49
  · cases h; exact ext7_50
  · cases h; exact ext7_51
  · cases h; exact ext7_52
  · cases h; exact ext7_53
  · cases h; exact ext7_54
  · cases h; exact ext7_55
  · cases h; exact ext7_56
  · cases h; exact ext7_57
  · cases h; exact ext7_58
  · cases h; exact ext7_59

def ext7Block06 : List (Nat × Nat × Nat) := [
  (10581, 46416392, 2),
  (10837, 35228720, 2),
  (10837, 9783848, 2),
  (10837, 5031448, 2),
  (5461, 42805540, 1),
  (9557, 1843460, 2),
  (9557, 43854116, 2),
  (5461, 39101716, 1),
  (9557, 47557940, 2),
  (10581, 35397892, 2),
  (5461, 14181132, 1),
  (9557, 47803180, 2)
]

theorem ext7Block06_ok : ∀ labs bits prev,
    (labs, bits, prev) ∈ ext7Block06 →
    extendB8 labs bits prev = false := by
  intro labs bits prev h
  simp only [ext7Block06, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h
  · cases h; exact ext7_60
  · cases h; exact ext7_61
  · cases h; exact ext7_62
  · cases h; exact ext7_63
  · cases h; exact ext7_64
  · cases h; exact ext7_65
  · cases h; exact ext7_66
  · cases h; exact ext7_67
  · cases h; exact ext7_68
  · cases h; exact ext7_69
  · cases h; exact ext7_70
  · cases h; exact ext7_71

def ext7Block07 : List (Nat × Nat × Nat) := [
  (5461, 43051170, 1),
  (9557, 123010, 2),
  (9557, 43116706, 2),
  (5461, 38364306, 1),
  (9557, 47803570, 2),
  (10581, 33677442, 2),
  (5461, 12952202, 1),
  (9557, 47557290, 2),
  (5461, 1950086, 1),
  (9557, 43895206, 2),
  (5461, 4030, 1),
  (9557, 43061182, 2)
]

theorem ext7Block07_ok : ∀ labs bits prev,
    (labs, bits, prev) ∈ ext7Block07 →
    extendB8 labs bits prev = false := by
  intro labs bits prev h
  simp only [ext7Block07, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h
  · cases h; exact ext7_72
  · cases h; exact ext7_73
  · cases h; exact ext7_74
  · cases h; exact ext7_75
  · cases h; exact ext7_76
  · cases h; exact ext7_77
  · cases h; exact ext7_78
  · cases h; exact ext7_79
  · cases h; exact ext7_80
  · cases h; exact ext7_81
  · cases h; exact ext7_82
  · cases h; exact ext7_83

def ext7Block08 : List (Nat × Nat × Nat) := [
  (10837, 1953726, 2),
  (10901, 48095362, 2),
  (10901, 126910, 2),
  (10917, 48095232, 2),
  (10917, 47976252, 2),
  (10917, 46255802, 2),
  (10917, 35237302, 2),
  (10917, 9792430, 2),
  (10917, 5040030, 2),
  (10917, 48099262, 2),
  (5461, 43059105, 1),
  (9557, 3969, 2)
]

theorem ext7Block08_ok : ∀ labs bits prev,
    (labs, bits, prev) ∈ ext7Block08 →
    extendB8 labs bits prev = false := by
  intro labs bits prev h
  simp only [ext7Block08, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h
  · cases h; exact ext7_84
  · cases h; exact ext7_85
  · cases h; exact ext7_86
  · cases h; exact ext7_87
  · cases h; exact ext7_88
  · cases h; exact ext7_89
  · cases h; exact ext7_90
  · cases h; exact ext7_91
  · cases h; exact ext7_92
  · cases h; exact ext7_93
  · cases h; exact ext7_94
  · cases h; exact ext7_95

def ext7Block09 : List (Nat × Nat × Nat) := [
  (9557, 43061153, 2),
  (5461, 38308753, 1),
  (9557, 47811505, 2),
  (10581, 33558401, 2),
  (5461, 12864905, 1),
  (9557, 47533481, 2),
  (5461, 1846917, 1),
  (9557, 43855525, 2),
  (5461, 123069, 1),
  (9557, 43116733, 2),
  (10837, 1961661, 2),
  (10901, 47976321, 2)
]

theorem ext7Block09_ok : ∀ labs bits prev,
    (labs, bits, prev) ∈ ext7Block09 →
    extendB8 labs bits prev = false := by
  intro labs bits prev h
  simp only [ext7Block09, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h
  · cases h; exact ext7_96
  · cases h; exact ext7_97
  · cases h; exact ext7_98
  · cases h; exact ext7_99
  · cases h; exact ext7_100
  · cases h; exact ext7_101
  · cases h; exact ext7_102
  · cases h; exact ext7_103
  · cases h; exact ext7_104
  · cases h; exact ext7_105
  · cases h; exact ext7_106
  · cases h; exact ext7_107

def ext7Block10 : List (Nat × Nat × Nat) := [
  (10901, 126909, 2),
  (5461, 126723, 1),
  (9557, 43118371, 2),
  (5461, 1843515, 1),
  (9557, 43854139, 2),
  (10837, 1961787, 2),
  (5461, 12862007, 1),
  (9557, 47532599, 2),
  (5461, 38306863, 1),
  (9557, 47811631, 2),
  (5461, 43059231, 1),
  (9557, 63, 2)
]

theorem ext7Block10_ok : ∀ labs bits prev,
    (labs, bits, prev) ∈ ext7Block10 →
    extendB8 labs bits prev = false := by
  intro labs bits prev h
  simp only [ext7Block10, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h
  · cases h; exact ext7_108
  · cases h; exact ext7_109
  · cases h; exact ext7_110
  · cases h; exact ext7_111
  · cases h; exact ext7_112
  · cases h; exact ext7_113
  · cases h; exact ext7_114
  · cases h; exact ext7_115
  · cases h; exact ext7_116
  · cases h; exact ext7_117
  · cases h; exact ext7_118
  · cases h; exact ext7_119

def ext7Block11 : List (Nat × Nat × Nat) := [
  (9557, 43059263, 2),
  (10581, 33554495, 2),
  (10901, 47972415, 2),
  (10901, 126783, 2),
  (10837, 33563015, 2),
  (10837, 8397191, 2),
  (10837, 4202887, 2),
  (10901, 5243011, 2),
  (10901, 8913027, 2),
  (10901, 33816707, 2),
  (10917, 48099201, 2),
  (10917, 48095295, 2)
]

theorem ext7Block11_ok : ∀ labs bits prev,
    (labs, bits, prev) ∈ ext7Block11 →
    extendB8 labs bits prev = false := by
  intro labs bits prev h
  simp only [ext7Block11, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h
  · cases h; exact ext7_120
  · cases h; exact ext7_121
  · cases h; exact ext7_122
  · cases h; exact ext7_123
  · cases h; exact ext7_124
  · cases h; exact ext7_125
  · cases h; exact ext7_126
  · cases h; exact ext7_127
  · cases h; exact ext7_128
  · cases h; exact ext7_129
  · cases h; exact ext7_130
  · cases h; exact ext7_131

def ext7Block12 : List (Nat × Nat × Nat) := [
  (10921, 48095232, 2),
  (10921, 5040128, 2),
  (10921, 9790464, 2),
  (10921, 35234304, 2),
  (10921, 46149120, 2),
  (10921, 46252288, 2),
  (10921, 35147008, 2),
  (10921, 9734912, 2),
  (10921, 5048064, 2),
  (10921, 47976192, 2),
  (10921, 47972480, 2),
  (10921, 33918080, 2)
]

theorem ext7Block12_ok : ∀ labs bits prev,
    (labs, bits, prev) ∈ ext7Block12 →
    extendB8 labs bits prev = false := by
  intro labs bits prev h
  simp only [ext7Block12, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h
  · cases h; exact ext7_132
  · cases h; exact ext7_133
  · cases h; exact ext7_134
  · cases h; exact ext7_135
  · cases h; exact ext7_136
  · cases h; exact ext7_137
  · cases h; exact ext7_138
  · cases h; exact ext7_139
  · cases h; exact ext7_140
  · cases h; exact ext7_141
  · cases h; exact ext7_142
  · cases h; exact ext7_143

def ext7Block13 : List (Nat × Nat × Nat) := [
  (10921, 8997504, 2),
  (10921, 5293696, 2),
  (10921, 46255744, 2),
  (10921, 5319040, 2),
  (10921, 8955264, 2),
  (10921, 35237248, 2),
  (10921, 33842048, 2),
  (10921, 9792384, 2),
  (10921, 5040000, 2),
  (10921, 48095294, 2),
  (10921, 47976253, 2),
  (10921, 46255803, 2)
]

theorem ext7Block13_ok : ∀ labs bits prev,
    (labs, bits, prev) ∈ ext7Block13 →
    extendB8 labs bits prev = false := by
  intro labs bits prev h
  simp only [ext7Block13, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h
  · cases h; exact ext7_144
  · cases h; exact ext7_145
  · cases h; exact ext7_146
  · cases h; exact ext7_147
  · cases h; exact ext7_148
  · cases h; exact ext7_149
  · cases h; exact ext7_150
  · cases h; exact ext7_151
  · cases h; exact ext7_152
  · cases h; exact ext7_153
  · cases h; exact ext7_154
  · cases h; exact ext7_155

def ext7Block14 : List (Nat × Nat × Nat) := [
  (10921, 35237303, 2),
  (10921, 9792431, 2),
  (10921, 5040031, 2),
  (10922, 5040032, 2),
  (10922, 9792400, 2),
  (10922, 35237256, 2),
  (10922, 46255748, 2),
  (10922, 47972540, 2),
  (10922, 47976194, 2),
  (10922, 46252346, 2),
  (10922, 35234358, 2),
  (10922, 9790510, 2)
]

theorem ext7Block14_ok : ∀ labs bits prev,
    (labs, bits, prev) ∈ ext7Block14 →
    extendB8 labs bits prev = false := by
  intro labs bits prev h
  simp only [ext7Block14, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h
  · cases h; exact ext7_156
  · cases h; exact ext7_157
  · cases h; exact ext7_158
  · cases h; exact ext7_159
  · cases h; exact ext7_160
  · cases h; exact ext7_161
  · cases h; exact ext7_162
  · cases h; exact ext7_163
  · cases h; exact ext7_164
  · cases h; exact ext7_165
  · cases h; exact ext7_166
  · cases h; exact ext7_167

def ext7Block15 : List (Nat × Nat × Nat) := [
  (10922, 5040158, 2),
  (10922, 48095233, 2),
  (10922, 46149177, 2),
  (10922, 35147061, 2),
  (10922, 9734957, 2),
  (10922, 5048093, 2),
  (10922, 33918131, 2),
  (10922, 8997547, 2),
  (10922, 5293723, 2),
  (10922, 5319079, 2),
  (10922, 8955287, 2),
  (10922, 33842063, 2)
]

theorem ext7Block15_ok : ∀ labs bits prev,
    (labs, bits, prev) ∈ ext7Block15 →
    extendB8 labs bits prev = false := by
  intro labs bits prev h
  simp only [ext7Block15, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h
  · cases h; exact ext7_168
  · cases h; exact ext7_169
  · cases h; exact ext7_170
  · cases h; exact ext7_171
  · cases h; exact ext7_172
  · cases h; exact ext7_173
  · cases h; exact ext7_174
  · cases h; exact ext7_175
  · cases h; exact ext7_176
  · cases h; exact ext7_177
  · cases h; exact ext7_178
  · cases h; exact ext7_179

def ext7States : List (Nat × Nat × Nat) :=
  ext7Block01 ++ ext7Block02 ++ ext7Block03 ++ ext7Block04 ++ ext7Block05 ++ ext7Block06 ++ ext7Block07 ++ ext7Block08 ++ ext7Block09 ++ ext7Block10 ++ ext7Block11 ++ ext7Block12 ++ ext7Block13 ++ ext7Block14 ++ ext7Block15

theorem ext7States_ok : ∀ labs bits prev,
    (labs, bits, prev) ∈ ext7States →
    extendB8 labs bits prev = false := by
  intro labs bits prev h
  simp only [ext7States] at h
  rw [List.mem_append] at h
  rcases h with h | h
  swap
  · exact ext7Block15_ok labs bits prev h
  rw [List.mem_append] at h
  rcases h with h | h
  swap
  · exact ext7Block14_ok labs bits prev h
  rw [List.mem_append] at h
  rcases h with h | h
  swap
  · exact ext7Block13_ok labs bits prev h
  rw [List.mem_append] at h
  rcases h with h | h
  swap
  · exact ext7Block12_ok labs bits prev h
  rw [List.mem_append] at h
  rcases h with h | h
  swap
  · exact ext7Block11_ok labs bits prev h
  rw [List.mem_append] at h
  rcases h with h | h
  swap
  · exact ext7Block10_ok labs bits prev h
  rw [List.mem_append] at h
  rcases h with h | h
  swap
  · exact ext7Block09_ok labs bits prev h
  rw [List.mem_append] at h
  rcases h with h | h
  swap
  · exact ext7Block08_ok labs bits prev h
  rw [List.mem_append] at h
  rcases h with h | h
  swap
  · exact ext7Block07_ok labs bits prev h
  rw [List.mem_append] at h
  rcases h with h | h
  swap
  · exact ext7Block06_ok labs bits prev h
  rw [List.mem_append] at h
  rcases h with h | h
  swap
  · exact ext7Block05_ok labs bits prev h
  rw [List.mem_append] at h
  rcases h with h | h
  swap
  · exact ext7Block04_ok labs bits prev h
  rw [List.mem_append] at h
  rcases h with h | h
  swap
  · exact ext7Block03_ok labs bits prev h
  rw [List.mem_append] at h
  rcases h with h | h
  swap
  · exact ext7Block02_ok labs bits prev h
  exact ext7Block01_ok labs bits prev h

end Mod6Statements.CutM6Exact
