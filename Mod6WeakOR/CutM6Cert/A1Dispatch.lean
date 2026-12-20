import Mod6WeakOR.CutM6Cert.A1_01
import Mod6WeakOR.CutM6Cert.A1_02
import Mod6WeakOR.CutM6Cert.A1_03
import Mod6WeakOR.CutM6Cert.A1_04
import Mod6WeakOR.CutM6Cert.A1_05
import Mod6WeakOR.CutM6Cert.A1_06
import Mod6WeakOR.CutM6Cert.A1_07
import Mod6WeakOR.CutM6Cert.A1_08
import Mod6WeakOR.CutM6Cert.A1_09
import Mod6WeakOR.CutM6Cert.A1_10
import Mod6WeakOR.CutM6Cert.A1_11
import Mod6WeakOR.CutM6Cert.A1_12
import Mod6WeakOR.CutM6Cert.A1_13
import Mod6WeakOR.CutM6Cert.A1_14
import Mod6WeakOR.CutM6Cert.A1_15

set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

namespace Mod6Statements.CutM6Exact

def a1Block01 : List (Nat × Nat) := [
  (5440, 5631935),
  (5440, 5894079),
  (5440, 9301951),
  (5440, 10088383),
  (5440, 13234111),
  (5440, 13758399),
  (5440, 34467775),
  (5440, 34992063),
  (5440, 38137791),
  (5440, 38924223),
  (5440, 42332095),
  (5440, 42594239)
]

theorem a1Block01_ok : ∀ labs bits,
    (labs, bits) ∈ a1Block01 → extendA1 labs bits = false := by
  intro labs bits h
  simp only [a1Block01, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h
  · cases h; exact a1_0
  · cases h; exact a1_1
  · cases h; exact a1_2
  · cases h; exact a1_3
  · cases h; exact a1_4
  · cases h; exact a1_5
  · cases h; exact a1_6
  · cases h; exact a1_7
  · cases h; exact a1_8
  · cases h; exact a1_9
  · cases h; exact a1_10
  · cases h; exact a1_11

def a1Block02 : List (Nat × Nat) := [
  (5456, 5607359),
  (5456, 5853119),
  (5456, 9277375),
  (5456, 10014655),
  (5456, 13184959),
  (5456, 13676479),
  (5456, 34426815),
  (5456, 34918335),
  (5456, 38088639),
  (5456, 38825919),
  (5456, 42250175),
  (5456, 42495935)
]

theorem a1Block02_ok : ∀ labs bits,
    (labs, bits) ∈ a1Block02 → extendA1 labs bits = false := by
  intro labs bits h
  simp only [a1Block02, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h
  · cases h; exact a1_12
  · cases h; exact a1_13
  · cases h; exact a1_14
  · cases h; exact a1_15
  · cases h; exact a1_16
  · cases h; exact a1_17
  · cases h; exact a1_18
  · cases h; exact a1_19
  · cases h; exact a1_20
  · cases h; exact a1_21
  · cases h; exact a1_22
  · cases h; exact a1_23

def a1Block03 : List (Nat × Nat) := [
  (5461, 4030),
  (5461, 123069),
  (5461, 126723),
  (5461, 1843515),
  (5461, 1846917),
  (5461, 1950086),
  (5461, 12862007),
  (5461, 12864905),
  (5461, 12952202),
  (5461, 14181132),
  (5461, 14257200),
  (5461, 38306863)
]

theorem a1Block03_ok : ∀ labs bits,
    (labs, bits) ∈ a1Block03 → extendA1 labs bits = false := by
  intro labs bits h
  simp only [a1Block03, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h
  · cases h; exact a1_24
  · cases h; exact a1_25
  · cases h; exact a1_26
  · cases h; exact a1_27
  · cases h; exact a1_28
  · cases h; exact a1_29
  · cases h; exact a1_30
  · cases h; exact a1_31
  · cases h; exact a1_32
  · cases h; exact a1_33
  · cases h; exact a1_34
  · cases h; exact a1_35

def a1Block04 : List (Nat × Nat) := [
  (5461, 38308753),
  (5461, 38364306),
  (5461, 39101716),
  (5461, 39143976),
  (5461, 42780184),
  (5461, 42805540),
  (5461, 43051170),
  (5461, 43059105),
  (5461, 43059231),
  (9557, 63),
  (9557, 3969),
  (9557, 123010)
]

theorem a1Block04_ok : ∀ labs bits,
    (labs, bits) ∈ a1Block04 → extendA1 labs bits = false := by
  intro labs bits h
  simp only [a1Block04, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h
  · cases h; exact a1_36
  · cases h; exact a1_37
  · cases h; exact a1_38
  · cases h; exact a1_39
  · cases h; exact a1_40
  · cases h; exact a1_41
  · cases h; exact a1_42
  · cases h; exact a1_43
  · cases h; exact a1_44
  · cases h; exact a1_45
  · cases h; exact a1_46
  · cases h; exact a1_47

def a1Block05 : List (Nat × Nat) := [
  (9557, 1843460),
  (9557, 12861960),
  (9557, 38306832),
  (9557, 43059263),
  (9557, 43061153),
  (9557, 43061182),
  (9557, 43116706),
  (9557, 43116733),
  (9557, 43118371),
  (9557, 43854116),
  (9557, 43854139),
  (9557, 43855525)
]

theorem a1Block05_ok : ∀ labs bits,
    (labs, bits) ∈ a1Block05 → extendA1 labs bits = false := by
  intro labs bits h
  simp only [a1Block05, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h
  · cases h; exact a1_48
  · cases h; exact a1_49
  · cases h; exact a1_50
  · cases h; exact a1_51
  · cases h; exact a1_52
  · cases h; exact a1_53
  · cases h; exact a1_54
  · cases h; exact a1_55
  · cases h; exact a1_56
  · cases h; exact a1_57
  · cases h; exact a1_58
  · cases h; exact a1_59

def a1Block06 : List (Nat × Nat) := [
  (9557, 43895206),
  (9557, 43896376),
  (9557, 47532584),
  (9557, 47532599),
  (9557, 47533481),
  (9557, 47557290),
  (9557, 47557940),
  (9557, 47803180),
  (9557, 47803570),
  (9557, 47811505),
  (9557, 47811631),
  (9557, 47811632)
]

theorem a1Block06_ok : ∀ labs bits,
    (labs, bits) ∈ a1Block06 → extendA1 labs bits = false := by
  intro labs bits h
  simp only [a1Block06, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h
  · cases h; exact a1_60
  · cases h; exact a1_61
  · cases h; exact a1_62
  · cases h; exact a1_63
  · cases h; exact a1_64
  · cases h; exact a1_65
  · cases h; exact a1_66
  · cases h; exact a1_67
  · cases h; exact a1_68
  · cases h; exact a1_69
  · cases h; exact a1_70
  · cases h; exact a1_71

def a1Block07 : List (Nat × Nat) := [
  (10581, 4752400),
  (10581, 9504800),
  (10581, 33554432),
  (10581, 33554495),
  (10581, 33558401),
  (10581, 33677442),
  (10581, 35397892),
  (10581, 46416392),
  (10581, 47811632),
  (10837, 1953726),
  (10837, 1961661),
  (10837, 1961787)
]

theorem a1Block07_ok : ∀ labs bits,
    (labs, bits) ∈ a1Block07 → extendA1 labs bits = false := by
  intro labs bits h
  simp only [a1Block07, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h
  · cases h; exact a1_72
  · cases h; exact a1_73
  · cases h; exact a1_74
  · cases h; exact a1_75
  · cases h; exact a1_76
  · cases h; exact a1_77
  · cases h; exact a1_78
  · cases h; exact a1_79
  · cases h; exact a1_80
  · cases h; exact a1_81
  · cases h; exact a1_82
  · cases h; exact a1_83

def a1Block08 : List (Nat × Nat) := [
  (10837, 4202887),
  (10837, 5031448),
  (10837, 8397191),
  (10837, 9783848),
  (10837, 33563015),
  (10837, 35228720),
  (10880, 5505024),
  (10880, 5767168),
  (10880, 9175040),
  (10880, 9961472),
  (10880, 13107200),
  (10880, 13631488)
]

theorem a1Block08_ok : ∀ labs bits,
    (labs, bits) ∈ a1Block08 → extendA1 labs bits = false := by
  intro labs bits h
  simp only [a1Block08, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h
  · cases h; exact a1_84
  · cases h; exact a1_85
  · cases h; exact a1_86
  · cases h; exact a1_87
  · cases h; exact a1_88
  · cases h; exact a1_89
  · cases h; exact a1_90
  · cases h; exact a1_91
  · cases h; exact a1_92
  · cases h; exact a1_93
  · cases h; exact a1_94
  · cases h; exact a1_95

def a1Block09 : List (Nat × Nat) := [
  (10880, 34340864),
  (10880, 34865152),
  (10880, 38010880),
  (10880, 38797312),
  (10880, 42205184),
  (10880, 42467328),
  (10901, 126783),
  (10901, 126909),
  (10901, 126910),
  (10901, 5243011),
  (10901, 8913027),
  (10901, 33816707)
]

theorem a1Block09_ok : ∀ labs bits,
    (labs, bits) ∈ a1Block09 → extendA1 labs bits = false := by
  intro labs bits h
  simp only [a1Block09, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h
  · cases h; exact a1_96
  · cases h; exact a1_97
  · cases h; exact a1_98
  · cases h; exact a1_99
  · cases h; exact a1_100
  · cases h; exact a1_101
  · cases h; exact a1_102
  · cases h; exact a1_103
  · cases h; exact a1_104
  · cases h; exact a1_105
  · cases h; exact a1_106
  · cases h; exact a1_107

def a1Block10 : List (Nat × Nat) := [
  (10901, 47972415),
  (10901, 47976321),
  (10901, 48095362),
  (10912, 5603328),
  (10912, 5849088),
  (10912, 9273344),
  (10912, 10010624),
  (10912, 13180928),
  (10912, 13672448),
  (10912, 34422784),
  (10912, 34914304),
  (10912, 38084608)
]

theorem a1Block10_ok : ∀ labs bits,
    (labs, bits) ∈ a1Block10 → extendA1 labs bits = false := by
  intro labs bits h
  simp only [a1Block10, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h
  · cases h; exact a1_108
  · cases h; exact a1_109
  · cases h; exact a1_110
  · cases h; exact a1_111
  · cases h; exact a1_112
  · cases h; exact a1_113
  · cases h; exact a1_114
  · cases h; exact a1_115
  · cases h; exact a1_116
  · cases h; exact a1_117
  · cases h; exact a1_118
  · cases h; exact a1_119

def a1Block11 : List (Nat × Nat) := [
  (10912, 38821888),
  (10912, 42246144),
  (10912, 42491904),
  (10917, 5040030),
  (10917, 9792430),
  (10917, 35237302),
  (10917, 46255802),
  (10917, 47976252),
  (10917, 48095232),
  (10917, 48095295),
  (10917, 48099201),
  (10917, 48099262)
]

theorem a1Block11_ok : ∀ labs bits,
    (labs, bits) ∈ a1Block11 → extendA1 labs bits = false := by
  intro labs bits h
  simp only [a1Block11, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h
  · cases h; exact a1_120
  · cases h; exact a1_121
  · cases h; exact a1_122
  · cases h; exact a1_123
  · cases h; exact a1_124
  · cases h; exact a1_125
  · cases h; exact a1_126
  · cases h; exact a1_127
  · cases h; exact a1_128
  · cases h; exact a1_129
  · cases h; exact a1_130
  · cases h; exact a1_131

def a1Block12 : List (Nat × Nat) := [
  (10921, 5040000),
  (10921, 5040031),
  (10921, 5040128),
  (10921, 5048064),
  (10921, 5293696),
  (10921, 5319040),
  (10921, 8955264),
  (10921, 8997504),
  (10921, 9734912),
  (10921, 9790464),
  (10921, 9792384),
  (10921, 9792431)
]

theorem a1Block12_ok : ∀ labs bits,
    (labs, bits) ∈ a1Block12 → extendA1 labs bits = false := by
  intro labs bits h
  simp only [a1Block12, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h
  · cases h; exact a1_132
  · cases h; exact a1_133
  · cases h; exact a1_134
  · cases h; exact a1_135
  · cases h; exact a1_136
  · cases h; exact a1_137
  · cases h; exact a1_138
  · cases h; exact a1_139
  · cases h; exact a1_140
  · cases h; exact a1_141
  · cases h; exact a1_142
  · cases h; exact a1_143

def a1Block13 : List (Nat × Nat) := [
  (10921, 33842048),
  (10921, 33918080),
  (10921, 35147008),
  (10921, 35234304),
  (10921, 35237248),
  (10921, 35237303),
  (10921, 46149120),
  (10921, 46252288),
  (10921, 46255744),
  (10921, 46255803),
  (10921, 47972480),
  (10921, 47976192)
]

theorem a1Block13_ok : ∀ labs bits,
    (labs, bits) ∈ a1Block13 → extendA1 labs bits = false := by
  intro labs bits h
  simp only [a1Block13, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h
  · cases h; exact a1_144
  · cases h; exact a1_145
  · cases h; exact a1_146
  · cases h; exact a1_147
  · cases h; exact a1_148
  · cases h; exact a1_149
  · cases h; exact a1_150
  · cases h; exact a1_151
  · cases h; exact a1_152
  · cases h; exact a1_153
  · cases h; exact a1_154
  · cases h; exact a1_155

def a1Block14 : List (Nat × Nat) := [
  (10921, 47976253),
  (10921, 48095232),
  (10921, 48095294),
  (10922, 5040032),
  (10922, 5040158),
  (10922, 5048093),
  (10922, 5293723),
  (10922, 5319079),
  (10922, 8955287),
  (10922, 8997547),
  (10922, 9734957),
  (10922, 9790510)
]

theorem a1Block14_ok : ∀ labs bits,
    (labs, bits) ∈ a1Block14 → extendA1 labs bits = false := by
  intro labs bits h
  simp only [a1Block14, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h
  · cases h; exact a1_156
  · cases h; exact a1_157
  · cases h; exact a1_158
  · cases h; exact a1_159
  · cases h; exact a1_160
  · cases h; exact a1_161
  · cases h; exact a1_162
  · cases h; exact a1_163
  · cases h; exact a1_164
  · cases h; exact a1_165
  · cases h; exact a1_166
  · cases h; exact a1_167

def a1Block15 : List (Nat × Nat) := [
  (10922, 9792400),
  (10922, 33842063),
  (10922, 33918131),
  (10922, 35147061),
  (10922, 35234358),
  (10922, 35237256),
  (10922, 46149177),
  (10922, 46252346),
  (10922, 46255748),
  (10922, 47972540),
  (10922, 47976194),
  (10922, 48095233)
]

theorem a1Block15_ok : ∀ labs bits,
    (labs, bits) ∈ a1Block15 → extendA1 labs bits = false := by
  intro labs bits h
  simp only [a1Block15, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h
  · cases h; exact a1_168
  · cases h; exact a1_169
  · cases h; exact a1_170
  · cases h; exact a1_171
  · cases h; exact a1_172
  · cases h; exact a1_173
  · cases h; exact a1_174
  · cases h; exact a1_175
  · cases h; exact a1_176
  · cases h; exact a1_177
  · cases h; exact a1_178
  · cases h; exact a1_179

def a1States : List (Nat × Nat) :=
  a1Block01 ++ a1Block02 ++ a1Block03 ++ a1Block04 ++ a1Block05 ++ a1Block06 ++ a1Block07 ++ a1Block08 ++ a1Block09 ++ a1Block10 ++ a1Block11 ++ a1Block12 ++ a1Block13 ++ a1Block14 ++ a1Block15

theorem a1States_ok : ∀ labs bits,
    (labs, bits) ∈ a1States → extendA1 labs bits = false := by
  intro labs bits h
  simp only [a1States] at h
  rw [List.mem_append] at h
  rcases h with h | h
  swap
  · exact a1Block15_ok labs bits h
  rw [List.mem_append] at h
  rcases h with h | h
  swap
  · exact a1Block14_ok labs bits h
  rw [List.mem_append] at h
  rcases h with h | h
  swap
  · exact a1Block13_ok labs bits h
  rw [List.mem_append] at h
  rcases h with h | h
  swap
  · exact a1Block12_ok labs bits h
  rw [List.mem_append] at h
  rcases h with h | h
  swap
  · exact a1Block11_ok labs bits h
  rw [List.mem_append] at h
  rcases h with h | h
  swap
  · exact a1Block10_ok labs bits h
  rw [List.mem_append] at h
  rcases h with h | h
  swap
  · exact a1Block09_ok labs bits h
  rw [List.mem_append] at h
  rcases h with h | h
  swap
  · exact a1Block08_ok labs bits h
  rw [List.mem_append] at h
  rcases h with h | h
  swap
  · exact a1Block07_ok labs bits h
  rw [List.mem_append] at h
  rcases h with h | h
  swap
  · exact a1Block06_ok labs bits h
  rw [List.mem_append] at h
  rcases h with h | h
  swap
  · exact a1Block05_ok labs bits h
  rw [List.mem_append] at h
  rcases h with h | h
  swap
  · exact a1Block04_ok labs bits h
  rw [List.mem_append] at h
  rcases h with h | h
  swap
  · exact a1Block03_ok labs bits h
  rw [List.mem_append] at h
  rcases h with h | h
  swap
  · exact a1Block02_ok labs bits h
  exact a1Block01_ok labs bits h

end Mod6Statements.CutM6Exact
