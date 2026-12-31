import OMAReductions.R_binary_xrays_of_permutations_score_sequences_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_binary_xrays_of_permutations_score_sequences_R1_H1_R1_H2_R1_H4

open OMA.R_binary_xrays_of_permutations_score_sequences_R1_H1_R1
open OMA.R_binary_xrays_of_permutations_score_sequences_R1_H1_R1_H2_R1

def gen (r : ℕ) : ℕ → ℕ → ℕ → List (List ℕ) :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List (List ℕ))
    (fun _ s _ => if s = 12 * 12 then [[]] else [])
    (fun i ih k s lo =>
      (List.range' lo ((2 * (12 * 12 - s) - i * (i + 1)) / (2 * (i + 1)) + 1 - lo)).flatMap
        (fun v => if (k + 1) * (k + 1) ≤ s + v then
          (ih (k + 1) (s + v) (v + 1)).map (v :: ·) else [])) r

def readRow (q : ℕ) : List ℕ :=
  [q / 17592186044416 % 16, q / 1099511627776 % 16, q / 68719476736 % 16, q / 4294967296 % 16,
   q / 268435456 % 16, q / 16777216 % 16, q / 1048576 % 16, q / 65536 % 16,
   q / 4096 % 16, q / 256 % 16, q / 16 % 16, q / 1 % 16]

def Realized (T : List ℕ) : Prop :=
  ∃ w : List ℕ, w.length = 12 ∧ (∀ a ∈ w, a < 12) ∧ w.Nodup ∧
    (∀ j : Fin 12, w.getD j 0 + 1 + j ∈ T) ∧
    (List.ofFn fun j : Fin 12 => w.getD j 0 + 1 + j).Nodup

def Selected (T : List ℕ) : Prop := T.headD 0 = 3

private theorem cover_3_4_5_6_7 : ∀ T ∈ gen 7 5 25 8, Realized ([3, 4, 5, 6, 7] ++ T) :=
  chunk 12 [3, 4, 5, 6, 7] _
    ([
      0x2413056789ab, 0x241305678ab9, 0x241305679a8b, 0x24130567a8b9, 0x2413056897ab, 0x241305697a8b,
      0x24130568a7b9, 0x241305689ab7, 0x24130569b8a7, 0x2413057869ab, 0x241305786ab9, 0x2413058697ab,
      0x241305796a8b, 0x24130586a7b9, 0x241305869ab7, 0x241305789a6b, 0x2413057a86b9, 0x241305968ab7,
      0x24130578ab96, 0x2413058a796b, 0x241305897ab6, 0x2413058b7a69, 0x2413067589ab, 0x241306758ab9,
      0x241306759a8b, 0x24130675a8b9, 0x2413075869ab, 0x241307586ab9, 0x2413068597ab, 0x241307596a8b,
      0x24130685a7b9, 0x241306859ab7, 0x241307589a6b, 0x2413075a86b9, 0x241306958ab7, 0x24130695b8a7,
      0x2413067895ab, 0x241306975a8b, 0x24130678a5b9, 0x241308579a6b, 0x2413067a85b9, 0x241308596ab7,
      0x2413067ab589, 0x24130679a85b, 0x241306789ab5, 0x24130678ab95, 0x2413068a79b5, 0x2413068a7b95,
      0x2413079685ab, 0x241307869a5b, 0x2413086a75b9, 0x241308956ab7, 0x241307a6958b, 0x241307869ab5,
      0x24130786ab95, 0x24130796a8b5, 0x24130796b8a5, 0x2413078b96a5, 0x241308b7a695
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_4_5_6_8_10 : ∀ T ∈ gen 6 6 36 11, Realized ([3, 4, 5, 6, 8, 10] ++ T) :=
  chunk 12 [3, 4, 5, 6, 8, 10] _
    ([
      0x2314506789ab, 0x231450678ab9, 0x231450679a8b, 0x23145067a8b9, 0x2314506897ab, 0x231450697a8b,
      0x23145068a7b9, 0x231450689ab7, 0x23145069b8a7, 0x2314507869ab, 0x231450786ab9, 0x2314508697ab,
      0x231450796a8b, 0x23145086a7b9, 0x231450869ab7, 0x231450789a6b, 0x2314507a86b9, 0x231450968ab7,
      0x23145078ab96, 0x2314508a796b, 0x231450897ab6, 0x2314508b7a69
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_4_5_6_8_11 : ∀ T ∈ gen 6 6 37 12, Realized ([3, 4, 5, 6, 8, 11] ++ T) :=
  chunk 12 [3, 4, 5, 6, 8, 11] _
    ([
      0x2350164789ab, 0x235016478ab9, 0x235016479a8b, 0x23501647a8b9, 0x2350164897ab, 0x235016497a8b,
      0x23501648a7b9, 0x235016489ab7, 0x23146059b8a7, 0x2314607589ab, 0x231460758ab9, 0x231460759a8b,
      0x23146075a8b9, 0x2350174869ab, 0x235017486ab9, 0x2314608597ab, 0x235017496a8b, 0x23146085a7b9,
      0x231460859ab7, 0x235017489a6b, 0x2350174a86b9, 0x231460958ab7, 0x23146095b8a7, 0x2314607895ab,
      0x231460975a8b, 0x23146078a5b9, 0x235018479a6b, 0x2314607a85b9, 0x235018496ab7, 0x2314607ab589,
      0x23146079a85b, 0x231460789ab5, 0x23146078ab95, 0x2314608a79b5, 0x2314608a7b95
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_4_5_6_8_12 : ∀ T ∈ gen 6 6 38 13, Realized ([3, 4, 5, 6, 8, 12] ++ T) :=
  chunk 12 [3, 4, 5, 6, 8, 12] _
    ([
      0x2350167849ab, 0x235016784ab9, 0x2350186497ab, 0x235016794a8b, 0x23501864a7b9, 0x235018649ab7,
      0x2314706895ab, 0x235016974a8b, 0x23147068a5b9, 0x231470859a6b, 0x2314706a85b9, 0x235016894ab7,
      0x2314706ab589, 0x23147069a85b, 0x231470689ab5, 0x23147068ab95, 0x2314709685ab, 0x235016789a4b,
      0x2350168a74b9, 0x235018946ab7, 0x231470a6958b, 0x231470869ab5, 0x23147086ab95, 0x23147096a8b5,
      0x23147096b8a5, 0x2314708b96a5
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_4_5_6_8_13 : ∀ T ∈ gen 6 6 39 14, Realized ([3, 4, 5, 6, 8, 13] ++ T) :=
  chunk 12 [3, 4, 5, 6, 8, 13] _
    ([
      0x231480975a6b, 0x231480a675b9, 0x23148096a57b, 0x235017869ab4, 0x2314807b6a59, 0x2314807a69b5,
      0x2314807a6b95, 0x2314807b96a5, 0x231480b7a695
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_4_5_6_8 : ∀ T ∈ gen 7 5 26 9, Realized ([3, 4, 5, 6, 8] ++ T) :=
  descend 12 gen (fun _ _ _ _ => rfl) (fun T => Realized ([3, 4, 5, 6, 8] ++ T))
    6 5 26 9 (by
      intro v hv hc
      have h : v = 9 ∨ v = 10 ∨ v = 11 ∨ v = 12 ∨ v = 13 := by
        simp only [List.mem_range'_1] at hv
        omega
      rcases h with rfl | rfl | rfl | rfl | rfl
      · exact by omega
      · exact cover_3_4_5_6_8_10
      · exact cover_3_4_5_6_8_11
      · exact cover_3_4_5_6_8_12
      · exact cover_3_4_5_6_8_13)

private theorem cover_3_4_5_6_9_10 : ∀ T ∈ gen 6 6 37 11, Realized ([3, 4, 5, 6, 9, 10] ++ T) :=
  chunk 12 [3, 4, 5, 6, 9, 10] _
    ([
      0x4130562789ab, 0x413056278ab9, 0x413056279a8b, 0x41305627a8b9, 0x4130562897ab, 0x413056297a8b,
      0x41305628a7b9, 0x413056289ab7, 0x23164059b8a7, 0x2316407589ab, 0x231640758ab9, 0x231640759a8b,
      0x23164075a8b9, 0x4130572869ab, 0x413057286ab9, 0x2316408597ab, 0x413057296a8b, 0x23164085a7b9,
      0x231640859ab7, 0x413057289a6b, 0x4130572a86b9, 0x231640958ab7, 0x23164095b8a7, 0x2316407895ab,
      0x231640975a8b, 0x23164078a5b9, 0x413058279a6b, 0x2316407a85b9, 0x413058296ab7, 0x2316407ab589,
      0x23164079a85b, 0x231640789ab5, 0x23164078ab95, 0x2316408a79b5, 0x2316408a7b95
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_4_5_6_9_11 : ∀ T ∈ gen 6 6 38 12, Realized ([3, 4, 5, 6, 9, 11] ++ T) :=
  chunk 12 [3, 4, 5, 6, 9, 11] _
    ([
      0x4205167389ab, 0x420516738ab9, 0x420516739a8b, 0x42051673a8b9, 0x4130752869ab, 0x413075286ab9,
      0x4205168397ab, 0x413075296a8b, 0x42051683a7b9, 0x420516839ab7, 0x413075289a6b, 0x4130752a86b9,
      0x420516938ab7, 0x23156094b8a7, 0x2315607849ab, 0x231560784ab9, 0x4205186397ab, 0x231560794a8b,
      0x42051863a7b9, 0x420518639ab7, 0x4130672895ab, 0x231560974a8b, 0x41306728a5b9, 0x420517839a6b,
      0x4130672a85b9, 0x231560894ab7, 0x2315608a4b97, 0x2315609a478b, 0x413067289ab5, 0x2315609b47a8,
      0x2315608974ab, 0x231560789a4b, 0x4130682a75b9, 0x420518936ab7, 0x23156079a84b, 0x231740869ab5,
      0x23156079ab48, 0x23156079a8b4, 0x23156079b8a4, 0x23156089ab74
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_4_5_6_9_12 : ∀ T ∈ gen 6 6 39 13, Realized ([3, 4, 5, 6, 9, 12] ++ T) :=
  chunk 12 [3, 4, 5, 6, 9, 12] _
    ([
      0x2315708649ab, 0x231570864ab9, 0x4205167893ab, 0x231570964a8b, 0x42051678a3b9, 0x413078259a6b,
      0x4205167a83b9, 0x236018594ab7, 0x2315706ab489, 0x2315708946ab, 0x236017589a4b, 0x4205168a73b9,
      0x231840956ab7, 0x23157069a84b, 0x236017849ab5, 0x23157069ab48, 0x23157069a8b4, 0x23157069b8a4,
      0x231570968a4b, 0x231570a864b9, 0x23157096a84b, 0x420516789ab3, 0x23157086ab94, 0x23157089a4b6,
      0x231570a69b48, 0x231570a69b84, 0x2315708ab964
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_4_5_6_9_13 : ∀ T ∈ gen 6 6 40 14, Realized ([3, 4, 5, 6, 9, 13] ++ T) :=
  chunk 12 [3, 4, 5, 6, 9, 13] _
    ([
      0x23158097a46b, 0x231580796ab4, 0x23158097a4b6, 0x2315807a6b94, 0x23158079ab46, 0x2315807ab964
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_4_5_6_9 : ∀ T ∈ gen 7 5 27 10, Realized ([3, 4, 5, 6, 9] ++ T) :=
  descend 12 gen (fun _ _ _ _ => rfl) (fun T => Realized ([3, 4, 5, 6, 9] ++ T))
    6 5 27 10 (by
      intro v hv hc
      have h : v = 10 ∨ v = 11 ∨ v = 12 ∨ v = 13 := by
        simp only [List.mem_range'_1] at hv
        omega
      rcases h with rfl | rfl | rfl | rfl
      · exact cover_3_4_5_6_9_10
      · exact cover_3_4_5_6_9_11
      · exact cover_3_4_5_6_9_12
      · exact cover_3_4_5_6_9_13)

private theorem cover_3_4_5_6_10_11 : ∀ T ∈ gen 6 6 39 12, Realized ([3, 4, 5, 6, 10, 11] ++ T) :=
  chunk 12 [3, 4, 5, 6, 10, 11] _
    ([
      0x2316704589ab, 0x231670458ab9, 0x231670459a8b, 0x23167045a8b9, 0x4130567829ab, 0x413056782ab9,
      0x4206185397ab, 0x413056792a8b, 0x42061853a7b9, 0x420618539ab7, 0x2316704895ab, 0x413056972a8b,
      0x23167048a5b9, 0x512074839a6b, 0x2316704a85b9, 0x413056892ab7, 0x2316704ab589, 0x23167049a85b,
      0x231670489ab5, 0x23167048ab95, 0x2316804759ab, 0x231680475ab9, 0x5120647893ab, 0x413057962a8b,
      0x51206478a3b9, 0x237018459a6b, 0x5120647a83b9, 0x413058692ab7, 0x2316804a5b97, 0x2316804975ab,
      0x512067389a4b, 0x5120648a73b9, 0x512084936ab7, 0x23168049a57b, 0x420617839ab5, 0x23168047ab95,
      0x2316804a79b5, 0x2316804a7b95, 0x231690478a5b, 0x2316a04857b9, 0x23169047a85b, 0x512064789ab3,
      0x23169047ab58, 0x23169047a8b5, 0x23169047b8a5, 0x2316904a8b57, 0x2316a048b975
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_4_5_6_10_12 : ∀ T ∈ gen 6 6 40 13, Realized ([3, 4, 5, 6, 10, 12] ++ T) :=
  chunk 12 [3, 4, 5, 6, 10, 12] _
    ([
      0x2316805794ab, 0x231690574a8b, 0x23168057a4b9, 0x2316709584ab, 0x413056789a2b, 0x4206185a73b9,
      0x231680945ab7, 0x231670a5948b, 0x231680749ab5, 0x231670a5b489, 0x231670894a5b, 0x231670a845b9,
      0x23167095a84b, 0x420617589ab3, 0x23167085ab94, 0x2316708a49b5, 0x231670a59b48, 0x231670a59b84,
      0x231670a8594b, 0x231670895ab4, 0x2316708a59b4, 0x2316708a5b94, 0x231670ab5849, 0x231670ab5894
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_4_5_6_10_13 : ∀ T ∈ gen 6 6 41 14, Realized ([3, 4, 5, 6, 10, 13] ++ T) :=
  chunk 12 [3, 4, 5, 6, 10, 13] _
    ([
      0x2316809a574b, 0x231680a759b4, 0x23168079b5a4, 0x2316807b95a4, 0x2316807ab945
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_4_5_6_10 : ∀ T ∈ gen 7 5 28 11, Realized ([3, 4, 5, 6, 10] ++ T) :=
  descend 12 gen (fun _ _ _ _ => rfl) (fun T => Realized ([3, 4, 5, 6, 10] ++ T))
    6 5 28 11 (by
      intro v hv hc
      have h : v = 11 ∨ v = 12 ∨ v = 13 := by
        simp only [List.mem_range'_1] at hv
        omega
      rcases h with rfl | rfl | rfl
      · exact cover_3_4_5_6_10_11
      · exact cover_3_4_5_6_10_12
      · exact cover_3_4_5_6_10_13)

private theorem cover_3_4_5_6_11 : ∀ T ∈ gen 7 5 29 12, Realized ([3, 4, 5, 6, 11] ++ T) :=
  chunk 12 [3, 4, 5, 6, 11] _
    ([
      0x2317805964ab, 0x231860759a4b, 0x2317805a64b9, 0x231960845ab7, 0x231790584a6b, 0x231780a456b9,
      0x2317905a468b, 0x413067589ab2, 0x23178056ab94, 0x23178059a4b6, 0x23178059b4a6, 0x23178059a64b,
      0x231780596ab4, 0x2317805a69b4, 0x2317805a6b94, 0x23178059ab46, 0x2317805ab964, 0x2317a058946b,
      0x2317a05689b4, 0x2317a0568b94, 0x2317905a6b84, 0x2317905b8a46, 0x2317809a64b5, 0x23179068ab45,
      0x231780b6a594
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_4_5_6_12 : ∀ T ∈ gen 7 5 30 13, Realized ([3, 4, 5, 6, 12] ++ T) :=
  chunk 12 [3, 4, 5, 6, 12] _
    ([
      0x2318906a7b45, 0x2318906b7a45
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_4_5_6 : ∀ T ∈ gen 8 4 18 7, Realized ([3, 4, 5, 6] ++ T) :=
  descend 12 gen (fun _ _ _ _ => rfl) (fun T => Realized ([3, 4, 5, 6] ++ T))
    7 4 18 7 (by
      intro v hv hc
      have h : v = 7 ∨ v = 8 ∨ v = 9 ∨ v = 10 ∨ v = 11 ∨ v = 12 := by
        simp only [List.mem_range'_1] at hv
        omega
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl
      · exact cover_3_4_5_6_7
      · exact cover_3_4_5_6_8
      · exact cover_3_4_5_6_9
      · exact cover_3_4_5_6_10
      · exact cover_3_4_5_6_11
      · exact cover_3_4_5_6_12)

private theorem cover_3_4_5_7_8_9 : ∀ T ∈ gen 6 6 36 10, Realized ([3, 4, 5, 7, 8, 9] ++ T) :=
  chunk 12 [3, 4, 5, 7, 8, 9] _
    ([
      0x2514036789ab, 0x251403678ab9, 0x251403679a8b, 0x25140367a8b9, 0x2514036897ab, 0x251403697a8b,
      0x25140368a7b9, 0x251403689ab7, 0x25140369b8a7, 0x2514037869ab, 0x251403786ab9, 0x2514038697ab,
      0x251403796a8b, 0x25140386a7b9, 0x251403869ab7, 0x251403789a6b, 0x2514037a86b9, 0x251403968ab7,
      0x25140378ab96, 0x2514038a796b, 0x251403897ab6, 0x2514038b7a69
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_4_5_7_8_10 : ∀ T ∈ gen 6 6 37 11, Realized ([3, 4, 5, 7, 8, 10] ++ T) :=
  chunk 12 [3, 4, 5, 7, 8, 10] _
    ([
      0x2314560789ab, 0x231456078ab9, 0x231456079a8b, 0x23145607a8b9, 0x2314560897ab, 0x231456097a8b,
      0x23145608a7b9, 0x231456089ab7, 0x23145609b8a7, 0x4206317589ab, 0x420631758ab9, 0x420631759a8b,
      0x42063175a8b9, 0x2314570869ab, 0x231457086ab9, 0x4206318597ab, 0x231457096a8b, 0x42063185a7b9,
      0x420631859ab7, 0x231457089a6b, 0x2314570a86b9, 0x420631958ab7, 0x23145708ab96, 0x4206317895ab,
      0x420631975a8b, 0x42063178a5b9, 0x231458079a6b, 0x4206317a85b9, 0x231458096ab7, 0x23145807ab96,
      0x2314580a796b, 0x420631789ab5, 0x2314580b7a69, 0x2314590a86b7, 0x2314590a7b68
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_4_5_7_8_11 : ∀ T ∈ gen 6 6 38 12, Realized ([3, 4, 5, 7, 8, 11] ++ T) :=
  chunk 12 [3, 4, 5, 7, 8, 11] _
    ([
      0x4150267389ab, 0x415026738ab9, 0x415026739a8b, 0x41502673a8b9, 0x2314750869ab, 0x231475086ab9,
      0x4150268397ab, 0x231475096a8b, 0x41502683a7b9, 0x415026839ab7, 0x231475089a6b, 0x2314750a86b9,
      0x415026938ab7, 0x23147508ab96, 0x2350617849ab, 0x235061784ab9, 0x4150286397ab, 0x235061794a8b,
      0x41502863a7b9, 0x415028639ab7, 0x2314670895ab, 0x235061974a8b, 0x23146708a5b9, 0x415027839a6b,
      0x2314670a85b9, 0x235061894ab7, 0x2314670ab589, 0x23146709a85b, 0x231467089ab5, 0x23146708ab95,
      0x2314680975ab, 0x235061789a4b, 0x2314680a75b9, 0x415028936ab7, 0x23146809a57b, 0x420731869ab5,
      0x23146807ab95, 0x2314680a79b5, 0x2314680a7b95, 0x2314690a8b57
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_4_5_7_8_12 : ∀ T ∈ gen 6 6 39 13, Realized ([3, 4, 5, 7, 8, 12] ++ T) :=
  chunk 12 [3, 4, 5, 7, 8, 12] _
    ([
      0x2314780569ab, 0x231478056ab9, 0x4150267893ab, 0x235071964a8b, 0x41502678a3b9, 0x231478059a6b,
      0x4150267a83b9, 0x261308594ab7, 0x23147805ab96, 0x2314790586ab, 0x261307589a4b, 0x4150268a73b9,
      0x420831956ab7, 0x23147905a86b, 0x261307849ab5, 0x23147905ab68, 0x23147a0589b6, 0x23147a058b96,
      0x231479068a5b, 0x23147a0685b9, 0x2314780a695b, 0x415026789ab3, 0x2314780b6a59, 0x23147809a5b6,
      0x2314780a6b95, 0x2314780b96a5, 0x2314790ab685
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_4_5_7_8_13 : ∀ T ∈ gen 6 6 40 14, Realized ([3, 4, 5, 7, 8, 13] ++ T) :=
  chunk 12 [3, 4, 5, 7, 8, 13] _
    ([
      0x23148906a75b, 0x231497086ab5, 0x23148a0695b7, 0x23148a06b579, 0x23148906ab75, 0x23148b069a57
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_4_5_7_8 : ∀ T ∈ gen 7 5 27 9, Realized ([3, 4, 5, 7, 8] ++ T) :=
  descend 12 gen (fun _ _ _ _ => rfl) (fun T => Realized ([3, 4, 5, 7, 8] ++ T))
    6 5 27 9 (by
      intro v hv hc
      have h : v = 9 ∨ v = 10 ∨ v = 11 ∨ v = 12 ∨ v = 13 := by
        simp only [List.mem_range'_1] at hv
        omega
      rcases h with rfl | rfl | rfl | rfl | rfl
      · exact cover_3_4_5_7_8_9
      · exact cover_3_4_5_7_8_10
      · exact cover_3_4_5_7_8_11
      · exact cover_3_4_5_7_8_12
      · exact cover_3_4_5_7_8_13)

private theorem cover_3_4_5_7_9_10 : ∀ T ∈ gen 6 6 38 11, Realized ([3, 4, 5, 7, 9, 10] ++ T) :=
  chunk 12 [3, 4, 5, 7, 9, 10] _
    ([
      0x2315640789ab, 0x231564078ab9, 0x231564079a8b, 0x23156407a8b9, 0x2315640897ab, 0x231564097a8b,
      0x23156408a7b9, 0x231564089ab7, 0x23156409b8a7, 0x2340567189ab, 0x234056718ab9, 0x234056719a8b,
      0x23405671a8b9, 0x2315740869ab, 0x231574086ab9, 0x2340568197ab, 0x231574096a8b, 0x23405681a7b9,
      0x234056819ab7, 0x231574089a6b, 0x2315740a86b9, 0x234056918ab7, 0x23157408ab96, 0x2516037849ab,
      0x251603784ab9, 0x2340586197ab, 0x251603794a8b, 0x23405861a7b9, 0x234058619ab7, 0x2316470895ab,
      0x251603974a8b, 0x23164708a5b9, 0x234057819a6b, 0x2316470a85b9, 0x251603894ab7, 0x23158407ab96,
      0x2315840a796b, 0x231647089ab5, 0x2315840b7a69, 0x2315940786ab, 0x251603789a4b, 0x2316480a75b9,
      0x234058916ab7, 0x23159407a86b, 0x237041869ab5, 0x23159407ab68, 0x2315940a86b7, 0x2315940a7b68,
      0x2315a4089b67
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_4_5_7_9_11 : ∀ T ∈ gen 6 6 39 12, Realized ([3, 4, 5, 7, 9, 11] ++ T) :=
  chunk 12 [3, 4, 5, 7, 9, 11] _
    ([
      0x2315670489ab, 0x231567048ab9, 0x231567049a8b, 0x23156704a8b9, 0x3145067829ab, 0x314506782ab9,
      0x2340685197ab, 0x314506792a8b, 0x23406851a7b9, 0x234068519ab7, 0x2360714895ab, 0x314506972a8b,
      0x23607148a5b9, 0x234075819a6b, 0x2360714a85b9, 0x314506892ab7, 0x23156904b8a7, 0x23156a04897b,
      0x236071489ab5, 0x23156a048b97, 0x2315680749ab, 0x231568074ab9, 0x4205617893ab, 0x314507962a8b,
      0x42056178a3b9, 0x231748059a6b, 0x4205617a83b9, 0x314508692ab7, 0x2315670ab489, 0x2315690847ab,
      0x231567089a4b, 0x4205618a73b9, 0x234085916ab7, 0x23156709a84b, 0x234067819ab5, 0x23156709ab48,
      0x23156709a8b4, 0x23156709b8a4, 0x231568097a4b, 0x23156a0784b9, 0x2315680a794b, 0x420561789ab3,
      0x23156807ab94, 0x2315690a84b7, 0x2315680ab749, 0x23156809ab74, 0x2315690b8a74
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_4_5_7_9_12 : ∀ T ∈ gen 6 6 40 13, Realized ([3, 4, 5, 7, 9, 12] ++ T) :=
  chunk 12 [3, 4, 5, 7, 9, 12] _
    ([
      0x2315860794ab, 0x231597046a8b, 0x23158607a4b9, 0x2315780946ab, 0x314506789a2b, 0x4160285a73b9,
      0x251803964ab7, 0x2315780a496b, 0x231847069ab5, 0x2315780b4a69, 0x231579084a6b, 0x2315a70486b9,
      0x2315790a468b, 0x416027589ab3, 0x2315790b46a8, 0x2315a60948b7, 0x2315790a4b68, 0x23157a094b86,
      0x23157809a64b, 0x231578096ab4, 0x23157906a8b4, 0x2315780a6b94, 0x23157809ab46, 0x2315780ab964
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_4_5_7_9_13 : ∀ T ∈ gen 6 6 41 14, Realized ([3, 4, 5, 7, 9, 13] ++ T) :=
  chunk 12 [3, 4, 5, 7, 9, 13] _
    ([
      0x23158a06974b, 0x23158906a7b4, 0x23158906b7a4, 0x23158906ab74, 0x23158b069a47
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_4_5_7_9 : ∀ T ∈ gen 7 5 28 10, Realized ([3, 4, 5, 7, 9] ++ T) :=
  descend 12 gen (fun _ _ _ _ => rfl) (fun T => Realized ([3, 4, 5, 7, 9] ++ T))
    6 5 28 10 (by
      intro v hv hc
      have h : v = 10 ∨ v = 11 ∨ v = 12 ∨ v = 13 := by
        simp only [List.mem_range'_1] at hv
        omega
      rcases h with rfl | rfl | rfl | rfl
      · exact cover_3_4_5_7_9_10
      · exact cover_3_4_5_7_9_11
      · exact cover_3_4_5_7_9_12
      · exact cover_3_4_5_7_9_13)

private theorem cover_3_4_5_7_10_11 : ∀ T ∈ gen 6 6 40 12, Realized ([3, 4, 5, 7, 10, 11] ++ T) :=
  chunk 12 [3, 4, 5, 7, 10, 11] _
    ([
      0x2316750849ab, 0x231675084ab9, 0x2318640597ab, 0x231675094a8b, 0x23186405a7b9, 0x231864059ab7,
      0x2318640759ab, 0x231864075ab9, 0x2340567891ab, 0x350174962a8b, 0x23405678a1b9, 0x231758049a6b,
      0x2340567a81b9, 0x314608592ab7, 0x2316750ab489, 0x2317590486ab, 0x231675089a4b, 0x2340568a71b9,
      0x314805926ab7, 0x23167509a84b, 0x237061849ab5, 0x23167509ab48, 0x23167509a8b4, 0x23167509b8a4,
      0x2316850794ab, 0x231695074a8b, 0x23168507a4b9, 0x2316850974ab, 0x314605789a2b, 0x2340586a71b9,
      0x251608934ab7, 0x23168509a47b, 0x231784069ab5, 0x23168509b4a7, 0x231685097a4b, 0x2317a40586b9,
      0x2316850a794b, 0x251607489ab3, 0x23168507ab94, 0x2316a50948b7, 0x2316850ab749, 0x23168509ab74,
      0x23169508a74b, 0x231695078ab4, 0x23169507a8b4, 0x23169507b8a4, 0x2316950a8b47, 0x2316950b8a74
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_4_5_7_10_12 : ∀ T ∈ gen 6 6 41 13, Realized ([3, 4, 5, 7, 10, 12] ++ T) :=
  chunk 12 [3, 4, 5, 7, 10, 12] _
    ([
      0x2316790584ab, 0x231678059a4b, 0x2318570a64b9, 0x231689045ab7, 0x231678094a5b, 0x231a570486b9,
      0x23167a05948b, 0x234056789ab1, 0x23167805ab94, 0x2316780a49b5, 0x23167b0594a8, 0x23167a05894b,
      0x231679058ab4, 0x23167905a8b4, 0x23167905b8a4, 0x23167b05a849, 0x23167b059a84, 0x23167a09584b,
      0x23167908a4b5, 0x23167809b5a4, 0x2316780b95a4, 0x2316780ab945
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_4_5_7_10_13 : ∀ T ∈ gen 6 6 42 14, Realized ([3, 4, 5, 7, 10, 13] ++ T) :=
  chunk 12 [3, 4, 5, 7, 10, 13] _
    ([
      0x2316890a57b4, 0x23169a074b85, 0x2316890b5a74
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_4_5_7_10 : ∀ T ∈ gen 7 5 29 11, Realized ([3, 4, 5, 7, 10] ++ T) :=
  descend 12 gen (fun _ _ _ _ => rfl) (fun T => Realized ([3, 4, 5, 7, 10] ++ T))
    6 5 29 11 (by
      intro v hv hc
      have h : v = 11 ∨ v = 12 ∨ v = 13 := by
        simp only [List.mem_range'_1] at hv
        omega
      rcases h with rfl | rfl | rfl
      · exact cover_3_4_5_7_10_11
      · exact cover_3_4_5_7_10_12
      · exact cover_3_4_5_7_10_13)

private theorem cover_3_4_5_7_11 : ∀ T ∈ gen 7 5 30 12, Realized ([3, 4, 5, 7, 11] ++ T) :=
  chunk 12 [3, 4, 5, 7, 11] _
    ([
      0x2317960845ab, 0x231786095a4b, 0x231a670485b9, 0x2317860a594b, 0x251807469ab3, 0x2317860b5a49,
      0x23178609a45b, 0x231796058ab4, 0x2317860a59b4, 0x2317860a5b94, 0x2317860b94a5, 0x2317a609485b,
      0x2317a60589b4, 0x23178609b5a4, 0x2317860b95a4, 0x2317860ab945, 0x2317a60958b4, 0x2317960b85a4,
      0x2317960ab584, 0x23178b0695a4, 0x23178b06a594
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_4_5_7_12 : ∀ T ∈ gen 7 5 31 13, Realized ([3, 4, 5, 7, 12] ++ T) :=
  chunk 12 [3, 4, 5, 7, 12] _
    ([
      0x2318b7095a46
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_4_5_7 : ∀ T ∈ gen 8 4 19 8, Realized ([3, 4, 5, 7] ++ T) :=
  descend 12 gen (fun _ _ _ _ => rfl) (fun T => Realized ([3, 4, 5, 7] ++ T))
    7 4 19 8 (by
      intro v hv hc
      have h : v = 8 ∨ v = 9 ∨ v = 10 ∨ v = 11 ∨ v = 12 := by
        simp only [List.mem_range'_1] at hv
        omega
      rcases h with rfl | rfl | rfl | rfl | rfl
      · exact cover_3_4_5_7_8
      · exact cover_3_4_5_7_9
      · exact cover_3_4_5_7_10
      · exact cover_3_4_5_7_11
      · exact cover_3_4_5_7_12)

private theorem cover_3_4_5_8_9_10 : ∀ T ∈ gen 6 6 39 11, Realized ([3, 4, 5, 8, 9, 10] ++ T) :=
  chunk 12 [3, 4, 5, 8, 9, 10] _
    ([
      0x2315647089ab, 0x231564708ab9, 0x231564709a8b, 0x23156470a8b9, 0x2714053869ab, 0x271405386ab9,
      0x2315648097ab, 0x271405396a8b, 0x23156480a7b9, 0x231564809ab7, 0x271405389a6b, 0x2714053a86b9,
      0x231564908ab7, 0x23156490b8a7, 0x2315746089ab, 0x231574608ab9, 0x231574609a8b, 0x23157460a8b9,
      0x2314567809ab, 0x231456780ab9, 0x4206385197ab, 0x231456790a8b, 0x42063851a7b9, 0x420638519ab7,
      0x2360741895ab, 0x231456970a8b, 0x23607418a5b9, 0x235074819a6b, 0x2360741a85b9, 0x231456890ab7,
      0x2314568a0b97, 0x2314569a078b, 0x236074189ab5, 0x2314569b07a8, 0x2314578609ab, 0x231457860ab9,
      0x2615047893ab, 0x231457960a8b, 0x26150478a3b9, 0x237048159a6b, 0x2615047a83b9, 0x231458690ab7,
      0x231457b609a8, 0x2314578906ab, 0x261507389a4b, 0x2615048a73b9, 0x235084916ab7, 0x2314578a096b,
      0x420637819ab5, 0x2314578b0a69, 0x231457a809b6, 0x2314579a0b68, 0x231458970a6b, 0x23145a8607b9,
      0x23145a86097b, 0x261504789ab3, 0x2314597b06a8, 0x231458a709b6, 0x231458a70b96, 0x2314589b07a6,
      0x231459b80a67
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_4_5_8_9_11 : ∀ T ∈ gen 6 6 40 12, Realized ([3, 4, 5, 8, 9, 11] ++ T) :=
  chunk 12 [3, 4, 5, 8, 9, 11] _
    ([
      0x2314675809ab, 0x231467580ab9, 0x2315864097ab, 0x231467590a8b, 0x23158640a7b9, 0x231586409ab7,
      0x2314685709ab, 0x231468570ab9, 0x2350467891ab, 0x231475960a8b, 0x23504678a1b9, 0x231578409a6b,
      0x2350467a81b9, 0x231468590ab7, 0x2314685a0b97, 0x2314695807ab, 0x261703589a4b, 0x2350468a71b9,
      0x420835916ab7, 0x2314695a078b, 0x231746809ab5, 0x2314695b07a8, 0x23146a5908b7, 0x23146a590b78,
      0x2315678094ab, 0x231469750a8b, 0x23156780a4b9, 0x2314689507ab, 0x316405789a2b, 0x2350486a71b9,
      0x231468950ab7, 0x231468a5097b, 0x231748609ab5, 0x231468a50b97, 0x231467890a5b, 0x231467a805b9,
      0x2314678a095b, 0x420567189ab3, 0x2314678b0a59, 0x2314678a09b5, 0x2314678a0b95, 0x2314679a0b85,
      0x231468a7095b, 0x231468970ab5, 0x2314689a05b7, 0x231468b70a59, 0x231468b709a5, 0x2314689b0a75
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_4_5_8_9_12 : ∀ T ∈ gen 6 6 41 13, Realized ([3, 4, 5, 8, 9, 12] ++ T) :=
  chunk 12 [3, 4, 5, 8, 9, 12] _
    ([
      0x2314786905ab, 0x231578609a4b, 0x2314786a05b9, 0x231496850ab7, 0x231478690a5b, 0x231478a506b9,
      0x2314786a095b, 0x235046789ab1, 0x2314786b0a59, 0x231478a509b6, 0x2314786a0b95, 0x231486a7095b,
      0x231486970ab5, 0x23147a8509b6, 0x2314796a0b58, 0x2314796a0b85, 0x23147b6a0958, 0x2314789a056b,
      0x23147a8609b5, 0x231479a60b58, 0x2314789b05a6, 0x231478ab0596
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_4_5_8_9_13 : ∀ T ∈ gen 6 6 42 14, Realized ([3, 4, 5, 8, 9, 13] ++ T) :=
  chunk 12 [3, 4, 5, 8, 9, 13] _
    ([
      0x2314897a06b5, 0x23149a670b85, 0x2314897b0a56
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_4_5_8_9 : ∀ T ∈ gen 7 5 29 10, Realized ([3, 4, 5, 8, 9] ++ T) :=
  descend 12 gen (fun _ _ _ _ => rfl) (fun T => Realized ([3, 4, 5, 8, 9] ++ T))
    6 5 29 10 (by
      intro v hv hc
      have h : v = 10 ∨ v = 11 ∨ v = 12 ∨ v = 13 := by
        simp only [List.mem_range'_1] at hv
        omega
      rcases h with rfl | rfl | rfl | rfl
      · exact cover_3_4_5_8_9_10
      · exact cover_3_4_5_8_9_11
      · exact cover_3_4_5_8_9_12
      · exact cover_3_4_5_8_9_13)

private theorem cover_3_4_5_8_10_11 : ∀ T ∈ gen 6 6 41 12, Realized ([3, 4, 5, 8, 10, 11] ++ T) :=
  chunk 12 [3, 4, 5, 8, 10, 11] _
    ([
      0x2316758049ab, 0x231675804ab9, 0x2314675890ab, 0x231675904a8b, 0x23146758a0b9, 0x231857409a6b,
      0x2314675a80b9, 0x261805394ab7, 0x2314675ab089, 0x2314685790ab, 0x231679405a8b, 0x23146857a0b9,
      0x2314685970ab, 0x231456789a0b, 0x4206385a71b9, 0x231864905ab7, 0x23145679a80b, 0x231678409ab5,
      0x23145679ab08, 0x231456897a0b, 0x23146a5780b9, 0x2314568a790b, 0x261704589ab3, 0x2314568b7a09,
      0x2314695a80b7, 0x2314568ab709, 0x2314569a8b07, 0x2314678950ab, 0x231457869a0b, 0x2314678a50b9,
      0x231695804ab7, 0x231457968a0b, 0x231467a850b9, 0x23145796a80b, 0x235064789ab1, 0x23145796ab08,
      0x231468a590b7, 0x231457a69b08, 0x23145789a60b, 0x231759608ab4, 0x23146a8590b7, 0x2314578ab609,
      0x23145789ab06, 0x2314579b8a06, 0x231458a7960b, 0x23146897a0b5, 0x23145a796b08, 0x23145897ab06,
      0x231458a7b906
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_4_5_8_10_12 : ∀ T ∈ gen 6 6 42 13, Realized ([3, 4, 5, 8, 10, 12] ++ T) :=
  chunk 12 [3, 4, 5, 8, 10, 12] _
    ([
      0x2314796850ab, 0x231697508a4b, 0x231478a560b9, 0x23149685a07b, 0x231457869ab0, 0x23145786ab90,
      0x23147869a05b, 0x231457968ab0, 0x23145796a8b0, 0x23145796b8a0, 0x231457a69b80, 0x2314796a805b,
      0x23145789a6b0, 0x23145789b6a0, 0x2314578b96a0, 0x2314578ab960, 0x231458a796b0, 0x23145897ab60,
      0x231458b7a690
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_4_5_8_10_13 : ∀ T ∈ gen 6 6 43 14, Realized ([3, 4, 5, 8, 10, 13] ++ T) :=
  chunk 12 [3, 4, 5, 8, 10, 13] _
    ([
      0x231497b860a5, 0x23149a67b085
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_4_5_8_10 : ∀ T ∈ gen 7 5 30 11, Realized ([3, 4, 5, 8, 10] ++ T) :=
  descend 12 gen (fun _ _ _ _ => rfl) (fun T => Realized ([3, 4, 5, 8, 10] ++ T))
    6 5 30 11 (by
      intro v hv hc
      have h : v = 11 ∨ v = 12 ∨ v = 13 := by
        simp only [List.mem_range'_1] at hv
        omega
      rcases h with rfl | rfl | rfl
      · exact cover_3_4_5_8_10_11
      · exact cover_3_4_5_8_10_12
      · exact cover_3_4_5_8_10_13)

private theorem cover_3_4_5_8_11 : ∀ T ∈ gen 7 5 31 12, Realized ([3, 4, 5, 8, 11] ++ T) :=
  chunk 12 [3, 4, 5, 8, 11] _
    ([
      0x231479685a0b, 0x23178a5064b9, 0x23147869a50b, 0x231467895ab0, 0x2314678a59b0, 0x2314678a5b90,
      0x23147a69580b, 0x231467a859b0, 0x231467a85b90, 0x2314679a5b80, 0x231467ab5890, 0x2314679a85b0,
      0x23146789ab50, 0x2314678ab950, 0x231468a79b50, 0x231468a7b950, 0x2314897ab605
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_4_5_8_12 : ∀ T ∈ gen 7 5 32 13, Realized ([3, 4, 5, 8, 12] ++ T) :=
  chunk 12 [3, 4, 5, 8, 12] _
    ([
      0x23148b7a6950
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_4_5_8 : ∀ T ∈ gen 8 4 20 9, Realized ([3, 4, 5, 8] ++ T) :=
  descend 12 gen (fun _ _ _ _ => rfl) (fun T => Realized ([3, 4, 5, 8] ++ T))
    7 4 20 9 (by
      intro v hv hc
      have h : v = 9 ∨ v = 10 ∨ v = 11 ∨ v = 12 := by
        simp only [List.mem_range'_1] at hv
        omega
      rcases h with rfl | rfl | rfl | rfl
      · exact cover_3_4_5_8_9
      · exact cover_3_4_5_8_10
      · exact cover_3_4_5_8_11
      · exact cover_3_4_5_8_12)

private theorem cover_3_4_5_9_10_11 : ∀ T ∈ gen 6 6 42 12, Realized ([3, 4, 5, 9, 10, 11] ++ T) :=
  chunk 12 [3, 4, 5, 9, 10, 11] _
    ([
      0x2316857409ab, 0x231685740ab9, 0x2315678490ab, 0x231679450a8b, 0x23156784a0b9, 0x2315679480ab,
      0x231574689a0b, 0x2315864a70b9, 0x231864950ab7, 0x23157469a80b, 0x271804639ab5, 0x23157469ab08,
      0x2315697480ab, 0x231574869a0b, 0x2315784a60b9, 0x231859460ab7, 0x231574968a0b, 0x231568a470b9,
      0x23157496a80b, 0x231564789ab0, 0x23156478ab90, 0x23156479a8b0, 0x23156479b8a0, 0x23157489a60b,
      0x231564897ab0, 0x2315648a79b0, 0x2315648a7b90, 0x23156489ab70, 0x2315649b8a70, 0x2315689740ab,
      0x231584796a0b, 0x231568a740b9, 0x2315847a690b, 0x271608459ab3, 0x2315847b6a09, 0x23158479a60b,
      0x231685790ab4, 0x2315689a40b7, 0x2315847ab609, 0x23158479ab06, 0x231584a7960b, 0x23156789a0b4,
      0x231584a7b609, 0x23158497ab06, 0x231584a7b906, 0x231568a790b4, 0x231594a86b07, 0x2315948b7a06
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_4_5_9_10_12 : ∀ T ∈ gen 6 6 43 13, Realized ([3, 4, 5, 9, 10, 12] ++ T) :=
  chunk 12 [3, 4, 5, 9, 10, 12] _
    ([
      0x231678950a4b, 0x23157a8640b9, 0x23157869a04b, 0x231584796ab0, 0x2315847a69b0, 0x2315847a6b90,
      0x2315789a406b, 0x23158479a6b0, 0x23158479b6a0, 0x2315847b96a0, 0x2315847ab960, 0x231584a796b0,
      0x23158497ab60, 0x231584b7a690, 0x231594a86b70, 0x231594a7b680
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_4_5_9_10_13 : ∀ T ∈ gen 6 6 44 14, Realized ([3, 4, 5, 9, 10, 13] ++ T) :=
  chunk 12 [3, 4, 5, 9, 10, 13] _
    ([
      0x2315897ab064
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_4_5_9_10 : ∀ T ∈ gen 7 5 31 11, Realized ([3, 4, 5, 9, 10] ++ T) :=
  descend 12 gen (fun _ _ _ _ => rfl) (fun T => Realized ([3, 4, 5, 9, 10] ++ T))
    6 5 31 11 (by
      intro v hv hc
      have h : v = 11 ∨ v = 12 ∨ v = 13 := by
        simp only [List.mem_range'_1] at hv
        omega
      rcases h with rfl | rfl | rfl
      · exact cover_3_4_5_9_10_11
      · exact cover_3_4_5_9_10_12
      · exact cover_3_4_5_9_10_13)

private theorem cover_3_4_5_9_11 : ∀ T ∈ gen 7 5 32 12, Realized ([3, 4, 5, 9, 11] ++ T) :=
  chunk 12 [3, 4, 5, 9, 11] _
    ([
      0x23157968a40b, 0x231568974ab0, 0x2315796a840b, 0x23156789a4b0, 0x23156789b4a0, 0x2315678b94a0,
      0x2315679a84b0, 0x2315679b84a0, 0x2315679ab480, 0x2315679a8b40, 0x2315679b8a40, 0x2315689ab740,
      0x23158b7a6904
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_4_5_9 : ∀ T ∈ gen 8 4 21 10, Realized ([3, 4, 5, 9] ++ T) :=
  descend 12 gen (fun _ _ _ _ => rfl) (fun T => Realized ([3, 4, 5, 9] ++ T))
    7 4 21 10 (by
      intro v hv hc
      have h : v = 10 ∨ v = 11 := by
        simp only [List.mem_range'_1] at hv
        omega
      rcases h with rfl | rfl
      · exact cover_3_4_5_9_10
      · exact cover_3_4_5_9_11)

private theorem cover_3_4_5_10 : ∀ T ∈ gen 8 4 22 11, Realized ([3, 4, 5, 10] ++ T) :=
  chunk 12 [3, 4, 5, 10] _
    ([
      0x23167a85940b, 0x23168597a4b0, 0x2316a5784b90, 0x231685a794b0, 0x23168579ab40, 0x2316857ab940,
      0x231695a84b70, 0x231685ab7490, 0x2316859ab740, 0x231695b8a740
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_4_5 : ∀ T ∈ gen 9 3 12 6, Realized ([3, 4, 5] ++ T) :=
  descend 12 gen (fun _ _ _ _ => rfl) (fun T => Realized ([3, 4, 5] ++ T))
    8 3 12 6 (by
      intro v hv hc
      have h : v = 6 ∨ v = 7 ∨ v = 8 ∨ v = 9 ∨ v = 10 := by
        simp only [List.mem_range'_1] at hv
        omega
      rcases h with rfl | rfl | rfl | rfl | rfl
      · exact cover_3_4_5_6
      · exact cover_3_4_5_7
      · exact cover_3_4_5_8
      · exact cover_3_4_5_9
      · exact cover_3_4_5_10)

private theorem cover_3_4_6_7_8_9 : ∀ T ∈ gen 6 6 37 10, Realized ([3, 4, 6, 7, 8, 9] ++ T) :=
  chunk 12 [3, 4, 6, 7, 8, 9] _
    ([
      0x2415360789ab, 0x241536078ab9, 0x241536079a8b, 0x24153607a8b9, 0x2415360897ab, 0x241536097a8b,
      0x24153608a7b9, 0x241536089ab7, 0x24153609b8a7, 0x2613407589ab, 0x261340758ab9, 0x261340759a8b,
      0x26134075a8b9, 0x2415370869ab, 0x241537086ab9, 0x2613408597ab, 0x241537096a8b, 0x26134085a7b9,
      0x261340859ab7, 0x241537089a6b, 0x2415370a86b9, 0x261340958ab7, 0x24153708ab96, 0x2613407895ab,
      0x261340975a8b, 0x26134078a5b9, 0x241538079a6b, 0x2613407a85b9, 0x241538096ab7, 0x24153807ab96,
      0x2415380a796b, 0x261340789ab5, 0x2415380b7a69, 0x2415390a86b7, 0x2415390a7b68
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_4_6_7_8_10 : ∀ T ∈ gen 6 6 38 11, Realized ([3, 4, 6, 7, 8, 10] ++ T) :=
  chunk 12 [3, 4, 6, 7, 8, 10] _
    ([
      0x2416350789ab, 0x241635078ab9, 0x241635079a8b, 0x24163507a8b9, 0x2416350897ab, 0x241635097a8b,
      0x24163508a7b9, 0x241635089ab7, 0x24163509b8a7, 0x3142567089ab, 0x314256708ab9, 0x314256709a8b,
      0x31425670a8b9, 0x3152740869ab, 0x315274086ab9, 0x3142568097ab, 0x315274096a8b, 0x31425680a7b9,
      0x314256809ab7, 0x315274089a6b, 0x3152740a86b9, 0x314256908ab7, 0x24135690b8a7, 0x2516307849ab,
      0x251630784ab9, 0x3142586097ab, 0x251630794a8b, 0x31425860a7b9, 0x314258609ab7, 0x2416370895ab,
      0x251630974a8b, 0x24163708a5b9, 0x314257809a6b, 0x2416370a85b9, 0x251630894ab7, 0x24135780ab96,
      0x24135790a86b, 0x241637089ab5, 0x24135790ab68, 0x2413589067ab, 0x251630789a4b, 0x2416380a75b9,
      0x314258906ab7, 0x241358a0697b, 0x247031869ab5, 0x241358a06b97, 0x241358a079b6, 0x24135890b7a6,
      0x241359a07b86
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_4_6_7_8_11 : ∀ T ∈ gen 6 6 39 12, Realized ([3, 4, 6, 7, 8, 11] ++ T) :=
  chunk 12 [3, 4, 6, 7, 8, 11] _
    ([
      0x2413675089ab, 0x241367508ab9, 0x241367509a8b, 0x24136750a8b9, 0x5140367829ab, 0x514036782ab9,
      0x3142685097ab, 0x514036792a8b, 0x31426850a7b9, 0x314268509ab7, 0x2613704895ab, 0x514036972a8b,
      0x26137048a5b9, 0x314275809a6b, 0x2613704a85b9, 0x514036892ab7, 0x24136950b8a7, 0x24136a50897b,
      0x261370489ab5, 0x24136a508b97, 0x2413678059ab, 0x241367805ab9, 0x2514607893ab, 0x514037962a8b,
      0x25146078a3b9, 0x241738059a6b, 0x2514607a83b9, 0x514038692ab7, 0x241367b059a8, 0x2413679085ab,
      0x315267089a4b, 0x2514608a73b9, 0x314285906ab7, 0x241367a0958b, 0x314267809ab5, 0x24136780ab95,
      0x24136790a8b5, 0x24136790b8a5, 0x241369708a5b, 0x24136a8057b9, 0x24136890a57b, 0x251460789ab3,
      0x24136890b5a7, 0x241368a095b7, 0x241368a0b579, 0x24136890ab75, 0x241369b07a85
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_4_6_7_8_12 : ∀ T ∈ gen 6 6 40 13, Realized ([3, 4, 6, 7, 8, 12] ++ T) :=
  chunk 12 [3, 4, 6, 7, 8, 12] _
    ([
      0x2413786095ab, 0x241397506a8b, 0x24137860a5b9, 0x2413975086ab, 0x514036789a2b, 0x2640185a73b9,
      0x241386905ab7, 0x241386a0597b, 0x241378609ab5, 0x24137860ab95, 0x241379608a5b, 0x24137a6085b9,
      0x24137960a85b, 0x264017589ab3, 0x24137960ab58, 0x24137960a8b5, 0x24137960b8a5, 0x24137a609b85,
      0x241378a0695b, 0x241378906ab5, 0x24137890a5b6, 0x241378b06a59, 0x241378b069a5, 0x241378b0a695
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_4_6_7_8_13 : ∀ T ∈ gen 6 6 41 14, Realized ([3, 4, 6, 7, 8, 13] ++ T) :=
  chunk 12 [3, 4, 6, 7, 8, 13] _
    ([
      0x24138a70956b, 0x24138970a6b5, 0x24138970b6a5, 0x24138970ab56, 0x24138b70a596
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_4_6_7_8 : ∀ T ∈ gen 7 5 28 9, Realized ([3, 4, 6, 7, 8] ++ T) :=
  descend 12 gen (fun _ _ _ _ => rfl) (fun T => Realized ([3, 4, 6, 7, 8] ++ T))
    6 5 28 9 (by
      intro v hv hc
      have h : v = 9 ∨ v = 10 ∨ v = 11 ∨ v = 12 ∨ v = 13 := by
        simp only [List.mem_range'_1] at hv
        omega
      rcases h with rfl | rfl | rfl | rfl | rfl
      · exact cover_3_4_6_7_8_9
      · exact cover_3_4_6_7_8_10
      · exact cover_3_4_6_7_8_11
      · exact cover_3_4_6_7_8_12
      · exact cover_3_4_6_7_8_13)

private theorem cover_3_4_6_7_9_10 : ∀ T ∈ gen 6 6 39 11, Realized ([3, 4, 6, 7, 9, 10] ++ T) :=
  chunk 12 [3, 4, 6, 7, 9, 10] _
    ([
      0x2516407389ab, 0x251640738ab9, 0x251640739a8b, 0x25164073a8b9, 0x2417530869ab, 0x241753086ab9,
      0x2516408397ab, 0x241753096a8b, 0x25164083a7b9, 0x251640839ab7, 0x241753089a6b, 0x2417530a86b9,
      0x251640938ab7, 0x24175308ab96, 0x2416730589ab, 0x241673058ab9, 0x241673059a8b, 0x24167305a8b9,
      0x2413567809ab, 0x241356780ab9, 0x3406285197ab, 0x241356790a8b, 0x34062851a7b9, 0x340628519ab7,
      0x2416730895ab, 0x241356970a8b, 0x24167308a5b9, 0x253074819a6b, 0x2416730a85b9, 0x241356890ab7,
      0x2413568a0b97, 0x2413569a078b, 0x241673089ab5, 0x2413569b07a8, 0x2413578609ab, 0x241357860ab9,
      0x2516407893ab, 0x241357960a8b, 0x25164078a3b9, 0x317248059a6b, 0x2516407a83b9, 0x241358690ab7,
      0x241357b609a8, 0x2413578906ab, 0x256017389a4b, 0x2516408a73b9, 0x253084916ab7, 0x2413578a096b,
      0x340627819ab5, 0x2413578b0a69, 0x241357a809b6, 0x2413579a0b68, 0x241358970a6b, 0x24135a8607b9,
      0x24135a86097b, 0x251640789ab3, 0x2413597b06a8, 0x241358a709b6, 0x241358a70b96, 0x2413589b07a6,
      0x241359b80a67
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_4_6_7_9_11 : ∀ T ∈ gen 6 6 40 12, Realized ([3, 4, 6, 7, 9, 11] ++ T) :=
  chunk 12 [3, 4, 6, 7, 9, 11] _
    ([
      0x2413675809ab, 0x241367580ab9, 0x2415860397ab, 0x241367590a8b, 0x24158603a7b9, 0x241586039ab7,
      0x2413685709ab, 0x241368570ab9, 0x2530467891ab, 0x241375960a8b, 0x25304678a1b9, 0x241578039a6b,
      0x2530467a81b9, 0x241368590ab7, 0x2413685a0b97, 0x2413695807ab, 0x271360589a4b, 0x2530468a71b9,
      0x340825916ab7, 0x2413695a078b, 0x271360849ab5, 0x2413695b07a8, 0x24136a5908b7, 0x24136a590b78,
      0x2415680793ab, 0x241369750a8b, 0x24156807a3b9, 0x2413689507ab, 0x314560789a2b, 0x2530486a71b9,
      0x241368950ab7, 0x241368a5097b, 0x241783069ab5, 0x241368a50b97, 0x241367890a5b, 0x241367a805b9,
      0x2413678a095b, 0x241567089ab3, 0x2413678b0a59, 0x2413678a09b5, 0x2413678a0b95, 0x2413679a0b85,
      0x241368a7095b, 0x241368970ab5, 0x2413689a05b7, 0x241368b70a59, 0x241368b709a5, 0x2413689b0a75
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_4_6_7_9_12 : ∀ T ∈ gen 6 6 41 13, Realized ([3, 4, 6, 7, 9, 12] ++ T) :=
  chunk 12 [3, 4, 6, 7, 9, 12] _
    ([
      0x2413786905ab, 0x241586079a3b, 0x2413786a05b9, 0x241396850ab7, 0x241378690a5b, 0x241378a506b9,
      0x2413786a095b, 0x253046789ab1, 0x2413786b0a59, 0x241378a509b6, 0x2413786a0b95, 0x241386a7095b,
      0x241386970ab5, 0x24137a8509b6, 0x2413796a0b58, 0x2413796a0b85, 0x24137b6a0958, 0x2413789a056b,
      0x24137a8609b5, 0x241379a60b58, 0x2413789b05a6, 0x241378ab0596
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_4_6_7_9_13 : ∀ T ∈ gen 6 6 42 14, Realized ([3, 4, 6, 7, 9, 13] ++ T) :=
  chunk 12 [3, 4, 6, 7, 9, 13] _
    ([
      0x2413897a06b5, 0x24139a670b85, 0x2413897b0a56
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_4_6_7_9 : ∀ T ∈ gen 7 5 29 10, Realized ([3, 4, 6, 7, 9] ++ T) :=
  descend 12 gen (fun _ _ _ _ => rfl) (fun T => Realized ([3, 4, 6, 7, 9] ++ T))
    6 5 29 10 (by
      intro v hv hc
      have h : v = 10 ∨ v = 11 ∨ v = 12 ∨ v = 13 := by
        simp only [List.mem_range'_1] at hv
        omega
      rcases h with rfl | rfl | rfl | rfl
      · exact cover_3_4_6_7_9_10
      · exact cover_3_4_6_7_9_11
      · exact cover_3_4_6_7_9_12
      · exact cover_3_4_6_7_9_13)

private theorem cover_3_4_6_7_10_11 : ∀ T ∈ gen 6 6 41 12, Realized ([3, 4, 6, 7, 10, 11] ++ T) :=
  chunk 12 [3, 4, 6, 7, 10, 11] _
    ([
      0x2416850739ab, 0x241685073ab9, 0x2413675890ab, 0x251670934a8b, 0x24136758a0b9, 0x241857039a6b,
      0x2413675a80b9, 0x241685093ab7, 0x2413675ab089, 0x2413685790ab, 0x241695073a8b, 0x24136857a0b9,
      0x2413685970ab, 0x241356789a0b, 0x3406285a71b9, 0x281360945ab7, 0x24135679a80b, 0x241678039ab5,
      0x24135679ab08, 0x241356897a0b, 0x24136a5780b9, 0x2413568a790b, 0x241675089ab3, 0x2413568b7a09,
      0x2413695a80b7, 0x2413568ab709, 0x2413569a8b07, 0x2413678950ab, 0x241357869a0b, 0x2413678a50b9,
      0x241689035ab7, 0x241357968a0b, 0x241367a850b9, 0x24135796a80b, 0x253064789ab1, 0x24135796ab08,
      0x241368a590b7, 0x241357a69b08, 0x24135789a60b, 0x241685097ab3, 0x24136a8590b7, 0x2413578ab609,
      0x24135789ab06, 0x2413579b8a06, 0x241358a7960b, 0x24136897a0b5, 0x24135a796b08, 0x24135897ab06,
      0x241358a7b906
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_4_6_7_10_12 : ∀ T ∈ gen 6 6 42 13, Realized ([3, 4, 6, 7, 10, 12] ++ T) :=
  chunk 12 [3, 4, 6, 7, 10, 12] _
    ([
      0x2413796850ab, 0x241679058a3b, 0x241378a560b9, 0x24139685a07b, 0x241357869ab0, 0x24135786ab90,
      0x24137869a05b, 0x241357968ab0, 0x24135796a8b0, 0x24135796b8a0, 0x241357a69b80, 0x2413796a805b,
      0x24135789a6b0, 0x24135789b6a0, 0x2413578b96a0, 0x2413578ab960, 0x241358a796b0, 0x24135897ab60,
      0x241358b7a690
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_4_6_7_10_13 : ∀ T ∈ gen 6 6 43 14, Realized ([3, 4, 6, 7, 10, 13] ++ T) :=
  chunk 12 [3, 4, 6, 7, 10, 13] _
    ([
      0x241397b860a5, 0x24139a67b085
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_4_6_7_10 : ∀ T ∈ gen 7 5 30 11, Realized ([3, 4, 6, 7, 10] ++ T) :=
  descend 12 gen (fun _ _ _ _ => rfl) (fun T => Realized ([3, 4, 6, 7, 10] ++ T))
    6 5 30 11 (by
      intro v hv hc
      have h : v = 11 ∨ v = 12 ∨ v = 13 := by
        simp only [List.mem_range'_1] at hv
        omega
      rcases h with rfl | rfl | rfl
      · exact cover_3_4_6_7_10_11
      · exact cover_3_4_6_7_10_12
      · exact cover_3_4_6_7_10_13)

private theorem cover_3_4_6_7_11 : ∀ T ∈ gen 7 5 31 12, Realized ([3, 4, 6, 7, 11] ++ T) :=
  chunk 12 [3, 4, 6, 7, 11] _
    ([
      0x241379685a0b, 0x2417a60853b9, 0x24137869a50b, 0x241367895ab0, 0x2413678a59b0, 0x2413678a5b90,
      0x24137a69580b, 0x241367a859b0, 0x241367a85b90, 0x2413679a5b80, 0x241367ab5890, 0x2413679a85b0,
      0x24136789ab50, 0x2413678ab950, 0x241368a79b50, 0x241368a7b950, 0x2413897ab605
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_4_6_7_12 : ∀ T ∈ gen 7 5 32 13, Realized ([3, 4, 6, 7, 12] ++ T) :=
  chunk 12 [3, 4, 6, 7, 12] _
    ([
      0x24138b7a6950
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_4_6_7 : ∀ T ∈ gen 8 4 20 8, Realized ([3, 4, 6, 7] ++ T) :=
  descend 12 gen (fun _ _ _ _ => rfl) (fun T => Realized ([3, 4, 6, 7] ++ T))
    7 4 20 8 (by
      intro v hv hc
      have h : v = 8 ∨ v = 9 ∨ v = 10 ∨ v = 11 ∨ v = 12 := by
        simp only [List.mem_range'_1] at hv
        omega
      rcases h with rfl | rfl | rfl | rfl | rfl
      · exact cover_3_4_6_7_8
      · exact cover_3_4_6_7_9
      · exact cover_3_4_6_7_10
      · exact cover_3_4_6_7_11
      · exact cover_3_4_6_7_12)

private theorem cover_3_4_6_8_9_10_11 : ∀ T ∈ gen 5 7 51 12, Realized ([3, 4, 6, 8, 9, 10, 11] ++ T) :=
  chunk 12 [3, 4, 6, 8, 9, 10, 11] _
    ([
      0x2415673089ab, 0x241567308ab9, 0x241567309a8b, 0x24156730a8b9, 0x2416357809ab, 0x241635780ab9,
      0x2415683097ab, 0x241635790a8b, 0x24156830a7b9, 0x241568309ab7, 0x2714603895ab, 0x241635970a8b,
      0x27146038a5b9, 0x241753809a6b, 0x2714603a85b9, 0x241635890ab7, 0x2416358a0b97, 0x2416359a078b,
      0x271460389ab5, 0x2416359b07a8
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_4_6_8_9_10_12 : ∀ T ∈ gen 5 7 52 13, Realized ([3, 4, 6, 8, 9, 10, 12] ++ T) :=
  chunk 12 [3, 4, 6, 8, 9, 10, 12] _
    ([
      0x2416375809ab, 0x241637580ab9, 0x2415863097ab, 0x241637590a8b, 0x24158630a7b9, 0x241586309ab7,
      0x2416385709ab, 0x241638570ab9, 0x2415367890ab, 0x315274960a8b, 0x24153678a0b9, 0x241578309a6b,
      0x2415367a80b9, 0x241638590ab7, 0x2415367ab089, 0x2415368970ab, 0x261570389a4b, 0x2415368a70b9,
      0x241853906ab7, 0x24153689a07b, 0x241673809ab5, 0x24153689b0a7, 0x2415369a80b7, 0x241536b970a8
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_4_6_8_9_10_13 : ∀ T ∈ gen 5 7 53 14, Realized ([3, 4, 6, 8, 9, 10, 13] ++ T) :=
  chunk 12 [3, 4, 6, 8, 9, 10, 13] _
    ([
      0x2415378690ab, 0x241639750a8b, 0x24153786a0b9, 0x2415379680ab, 0x315640789a2b, 0x2415386a70b9,
      0x241638950ab7, 0x241537a6908b, 0x241683709ab5, 0x241537a6b089, 0x241637890a5b, 0x241537a860b9,
      0x2415379a608b, 0x520647189ab3, 0x2415379b60a8, 0x24153789a0b6, 0x24153789b0a6, 0x2415379b80a6
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_4_6_8_9_10_14 : ∀ T ∈ gen 5 7 54 15, Realized ([3, 4, 6, 8, 9, 10, 14] ++ T) :=
  chunk 12 [3, 4, 6, 8, 9, 10, 14] _
    ([
      0x24153897a06b, 0x241638970ab5, 0x24153897a0b6, 0x24153897b0a6, 0x2415397b80a6, 0x2415389ab067
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_4_6_8_9_10 : ∀ T ∈ gen 6 6 40 11, Realized ([3, 4, 6, 8, 9, 10] ++ T) :=
  descend 12 gen (fun _ _ _ _ => rfl) (fun T => Realized ([3, 4, 6, 8, 9, 10] ++ T))
    5 6 40 11 (by
      intro v hv hc
      have h : v = 11 ∨ v = 12 ∨ v = 13 ∨ v = 14 := by
        simp only [List.mem_range'_1] at hv
        omega
      rcases h with rfl | rfl | rfl | rfl
      · exact cover_3_4_6_8_9_10_11
      · exact cover_3_4_6_8_9_10_12
      · exact cover_3_4_6_8_9_10_13
      · exact cover_3_4_6_8_9_10_14)

private theorem cover_3_4_6_8_9_11 : ∀ T ∈ gen 6 6 41 12, Realized ([3, 4, 6, 8, 9, 11] ++ T) :=
  chunk 12 [3, 4, 6, 8, 9, 11] _
    ([
      0x2417368509ab, 0x241736850ab9, 0x2615704893ab, 0x241736950a8b, 0x26157048a3b9, 0x241783509a6b,
      0x2615704a83b9, 0x241835690ab7, 0x241736b509a8, 0x2418637095ab, 0x241739560a8b, 0x24186370a5b9,
      0x2417385906ab, 0x241536789a0b, 0x2460385a71b9, 0x241835960ab7, 0x24153679a80b, 0x241863709ab5,
      0x24153679ab08, 0x241536897a0b, 0x241736a805b9, 0x2415368a790b, 0x261570489ab3, 0x2415368b7a09,
      0x2417368a09b5, 0x2415368ab709, 0x2415369a8b07, 0x2417386905ab, 0x241537869a0b, 0x2417386a05b9,
      0x241935860ab7, 0x241537968a0b, 0x241738a506b9, 0x24153796a80b, 0x245063789ab1, 0x24153796ab08,
      0x2417386a09b5, 0x241537a69b08, 0x24153789a60b, 0x241739680ab5, 0x24173a8509b6, 0x2415378ab609,
      0x24153789ab06, 0x2415379b8a06, 0x241538a7960b, 0x24173a8609b5, 0x24153a796b08, 0x24153897ab06,
      0x241538a7b906
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_4_6_8_9_12 : ∀ T ∈ gen 6 6 42 13, Realized ([3, 4, 6, 8, 9, 12] ++ T) :=
  chunk 12 [3, 4, 6, 8, 9, 12] _
    ([
      0x2418397506ab, 0x241839750a6b, 0x241837a605b9, 0x241a3685097b, 0x241537869ab0, 0x24153786ab90,
      0x241837a6095b, 0x241537968ab0, 0x24153796a8b0, 0x24153796b8a0, 0x241537a69b80, 0x2418379a056b,
      0x24153789a6b0, 0x24153789b6a0, 0x2415378b96a0, 0x2415378ab960, 0x241538a796b0, 0x24153897ab60,
      0x241538b7a690
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_4_6_8_9_13 : ∀ T ∈ gen 6 6 43 14, Realized ([3, 4, 6, 8, 9, 13] ++ T) :=
  chunk 12 [3, 4, 6, 8, 9, 13] _
    ([
      0x241a39680b75, 0x241b38690a57
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_4_6_8_9 : ∀ T ∈ gen 7 5 30 10, Realized ([3, 4, 6, 8, 9] ++ T) :=
  descend 12 gen (fun _ _ _ _ => rfl) (fun T => Realized ([3, 4, 6, 8, 9] ++ T))
    6 5 30 10 (by
      intro v hv hc
      have h : v = 10 ∨ v = 11 ∨ v = 12 ∨ v = 13 := by
        simp only [List.mem_range'_1] at hv
        omega
      rcases h with rfl | rfl | rfl | rfl
      · exact cover_3_4_6_8_9_10
      · exact cover_3_4_6_8_9_11
      · exact cover_3_4_6_8_9_12
      · exact cover_3_4_6_8_9_13)

private theorem cover_3_4_6_8_10_11 : ∀ T ∈ gen 6 6 42 12, Realized ([3, 4, 6, 8, 10, 11] ++ T) :=
  chunk 12 [3, 4, 6, 8, 10, 11] _
    ([
      0x2416857039ab, 0x241685703ab9, 0x2417368590ab, 0x241759603a8b, 0x24173685a0b9, 0x2417369580ab,
      0x241637589a0b, 0x2418356a70b9, 0x241685903ab7, 0x24163759a80b, 0x241786309ab5, 0x24163759ab08,
      0x2417368950ab, 0x241638579a0b, 0x2417368a50b9, 0x241869305ab7, 0x241638597a0b, 0x241736a850b9,
      0x2416385a790b, 0x315264789ab0, 0x24163578ab90, 0x24163579a8b0, 0x24163579b8a0, 0x24163958a70b,
      0x241635897ab0, 0x2416358a79b0, 0x2416358a7b90, 0x24163589ab70, 0x2416359b8a70, 0x2417396850ab,
      0x241637895a0b, 0x241738a560b9, 0x2416378a590b, 0x241758609ab3, 0x2416378b5a09, 0x241637a8590b,
      0x241968307ab5, 0x24173895a0b6, 0x2416379a5b08, 0x241637ab5809, 0x2416379a850b, 0x24173968a0b5,
      0x241637a8b509, 0x241637b8a509, 0x2416378ab905, 0x2417389a60b5, 0x24163897ab05, 0x2416389ab507
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_4_6_8_10_12 : ∀ T ∈ gen 6 6 43 13, Realized ([3, 4, 6, 8, 10, 12] ++ T) :=
  chunk 12 [3, 4, 6, 8, 10, 12] _
    ([
      0x241689507a3b, 0x24183a6750b9, 0x24183975a06b, 0x241637895ab0, 0x2416378a59b0, 0x2416378a5b90,
      0x241837a6905b, 0x241637a859b0, 0x241637a85b90, 0x2416379a5b80, 0x241637ab5890, 0x2416379a85b0,
      0x24163789ab50, 0x2416378ab950, 0x241638a79b50, 0x241638a7b950
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_4_6_8_10_13 : ∀ T ∈ gen 6 6 44 14, Realized ([3, 4, 6, 8, 10, 13] ++ T) :=
  chunk 12 [3, 4, 6, 8, 10, 13] _
    ([
      0x241a3968b075
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_4_6_8_10 : ∀ T ∈ gen 7 5 31 11, Realized ([3, 4, 6, 8, 10] ++ T) :=
  descend 12 gen (fun _ _ _ _ => rfl) (fun T => Realized ([3, 4, 6, 8, 10] ++ T))
    6 5 31 11 (by
      intro v hv hc
      have h : v = 11 ∨ v = 12 ∨ v = 13 := by
        simp only [List.mem_range'_1] at hv
        omega
      rcases h with rfl | rfl | rfl
      · exact cover_3_4_6_8_10_11
      · exact cover_3_4_6_8_10_12
      · exact cover_3_4_6_8_10_13)

private theorem cover_3_4_6_8_11 : ∀ T ∈ gen 7 5 32 12, Realized ([3, 4, 6, 8, 11] ++ T) :=
  chunk 12 [3, 4, 6, 8, 11] _
    ([
      0x24183975a60b, 0x241739685ab0, 0x2418396a570b, 0x24173869a5b0, 0x24173869b5a0, 0x2417386b95a0,
      0x24173a6958b0, 0x24173869ab50, 0x2417386ab950, 0x2417396a8b50, 0x2417396b8a50, 0x241738b96a50,
      0x24193a7b6805
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_4_6_8 : ∀ T ∈ gen 8 4 21 9, Realized ([3, 4, 6, 8] ++ T) :=
  descend 12 gen (fun _ _ _ _ => rfl) (fun T => Realized ([3, 4, 6, 8] ++ T))
    7 4 21 9 (by
      intro v hv hc
      have h : v = 9 ∨ v = 10 ∨ v = 11 := by
        simp only [List.mem_range'_1] at hv
        omega
      rcases h with rfl | rfl | rfl
      · exact cover_3_4_6_8_9
      · exact cover_3_4_6_8_10
      · exact cover_3_4_6_8_11)

private theorem cover_3_4_6_9_10 : ∀ T ∈ gen 7 5 32 11, Realized ([3, 4, 6, 9, 10] ++ T) :=
  chunk 12 [3, 4, 6, 9, 10] _
    ([
      0x2415786390ab, 0x241697530a8b, 0x24157863a0b9, 0x2415678930ab, 0x241586379a0b, 0x2415678a30b9,
      0x241869350ab7, 0x241586397a0b, 0x241567a830b9, 0x2415863a790b, 0x241567389ab0, 0x24156738ab90,
      0x24156739a8b0, 0x24156739b8a0, 0x2415689730ab, 0x241578396a0b, 0x241568a730b9, 0x2415783a690b,
      0x241568379ab0, 0x24156837ab90, 0x24157839a60b, 0x241568397ab0, 0x2415683a79b0, 0x2415683a7b90,
      0x24156839ab70, 0x2415793a860b, 0x24156938a7b0, 0x24156938b7a0, 0x24156938ab70, 0x2415693b8a70,
      0x241589367a0b, 0x2415a86370b9, 0x24158936a70b, 0x241758690ab3, 0x2415a86390b7, 0x2415973a6b08,
      0x24158a36970b, 0x24159a6380b7, 0x24158a36b709, 0x24158a369b07, 0x24158b369a07, 0x2415679a80b3,
      0x24158a396b07, 0x2415893ab607, 0x2415a8397b06, 0x24159b37a608, 0x24157968a03b, 0x241589367ab0,
      0x2415796a803b, 0x24158936a7b0, 0x24158936b7a0, 0x24158936ab70, 0x24158a3697b0, 0x24158b3679a0,
      0x24158a36b970, 0x24158a379b60, 0x2415893b7a60, 0x24159a37b860, 0x24158a7b9063
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_4_6_9_11 : ∀ T ∈ gen 7 5 33 12, Realized ([3, 4, 6, 9, 11] ++ T) :=
  chunk 12 [3, 4, 6, 9, 11] _
    ([
      0x2415789a630b, 0x24156897a3b0, 0x24156897b3a0, 0x241568a793b0, 0x24156789ab30, 0x2415678ab930,
      0x2415679a8b30, 0x2415679b8a30, 0x241569a8b370, 0x241569b8a730
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_4_6_9 : ∀ T ∈ gen 8 4 22 10, Realized ([3, 4, 6, 9] ++ T) :=
  descend 12 gen (fun _ _ _ _ => rfl) (fun T => Realized ([3, 4, 6, 9] ++ T))
    7 4 22 10 (by
      intro v hv hc
      have h : v = 10 ∨ v = 11 := by
        simp only [List.mem_range'_1] at hv
        omega
      rcases h with rfl | rfl
      · exact cover_3_4_6_9_10
      · exact cover_3_4_6_9_11)

private theorem cover_3_4_6_10 : ∀ T ∈ gen 8 4 23 11, Realized ([3, 4, 6, 10] ++ T) :=
  chunk 12 [3, 4, 6, 10] _
    ([
      0x241679a8530b, 0x2416958a73b0, 0x24168597ab30, 0x241685a79b30, 0x241685a7b930, 0x2416859ab730,
      0x2416a5b97380
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_4_6 : ∀ T ∈ gen 9 3 13 7, Realized ([3, 4, 6] ++ T) :=
  descend 12 gen (fun _ _ _ _ => rfl) (fun T => Realized ([3, 4, 6] ++ T))
    8 3 13 7 (by
      intro v hv hc
      have h : v = 7 ∨ v = 8 ∨ v = 9 ∨ v = 10 := by
        simp only [List.mem_range'_1] at hv
        omega
      rcases h with rfl | rfl | rfl | rfl
      · exact cover_3_4_6_7
      · exact cover_3_4_6_8
      · exact cover_3_4_6_9
      · exact cover_3_4_6_10)

private theorem cover_3_4_7_8_9_10_11 : ∀ T ∈ gen 5 7 52 12, Realized ([3, 4, 7, 8, 9, 10, 11] ++ T) :=
  chunk 12 [3, 4, 7, 8, 9, 10, 11] _
    ([
      0x2517463089ab, 0x251746308ab9, 0x251746309a8b, 0x25174630a8b9, 0x2514673809ab, 0x251467380ab9,
      0x2516834097ab, 0x251467390a8b, 0x25168340a7b9, 0x251683409ab7, 0x2514683709ab, 0x251468370ab9,
      0x2514637890ab, 0x251734960a8b, 0x25146378a0b9, 0x271358409a6b, 0x2514637a80b9, 0x251468390ab7,
      0x2514637ab089, 0x2514638970ab, 0x261753089a4b, 0x2514638a70b9, 0x281345906ab7, 0x25146389a07b,
      0x271364809ab5, 0x25146389b0a7, 0x2514639a80b7, 0x251463b970a8
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_4_7_8_9_10_12 : ∀ T ∈ gen 5 7 53 13, Realized ([3, 4, 7, 8, 9, 10, 12] ++ T) :=
  chunk 12 [3, 4, 7, 8, 9, 10, 12] _
    ([
      0x2514863709ab, 0x251486370ab9, 0x2514736890ab, 0x251637940a8b, 0x25147368a0b9, 0x251847309a6b,
      0x2514736a80b9, 0x251486390ab7, 0x2514736ab089, 0x2514738690ab, 0x251479360a8b, 0x25147386a0b9,
      0x2514739680ab, 0x256034789a1b, 0x3164285a70b9, 0x251638940ab7, 0x251473a6908b, 0x281346709ab5,
      0x251473a6b089, 0x251479380a6b, 0x251473a860b9, 0x2514739a608b, 0x261574089ab3, 0x2514739b60a8,
      0x25147389a0b6, 0x25147389b0a6, 0x2514739b80a6
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_4_7_8_9_10_13 : ∀ T ∈ gen 5 7 54 14, Realized ([3, 4, 7, 8, 9, 10, 13] ++ T) :=
  chunk 12 [3, 4, 7, 8, 9, 10, 13] _
    ([
      0x2514837960ab, 0x251647809a3b, 0x2514837a60b9, 0x251489360ab7, 0x251497380a6b, 0x251483a670b9,
      0x25148396a07b, 0x256034789ab1, 0x25148396b0a7, 0x25148379a0b6, 0x25148379b0a6, 0x25148397a06b,
      0x251637890ab4, 0x25148397a0b6, 0x25148397b0a6, 0x251483b7a069, 0x2514839ab067
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_4_7_8_9_10_14 : ∀ T ∈ gen 5 7 55 15, Realized ([3, 4, 7, 8, 9, 10, 14] ++ T) :=
  chunk 12 [3, 4, 7, 8, 9, 10, 14] _
    ([
      0x251493a8607b, 0x251493a860b7, 0x2514b37960a8, 0x2514938b70a6, 0x2514938ab067
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_4_7_8_9_10 : ∀ T ∈ gen 6 6 41 11, Realized ([3, 4, 7, 8, 9, 10] ++ T) :=
  descend 12 gen (fun _ _ _ _ => rfl) (fun T => Realized ([3, 4, 7, 8, 9, 10] ++ T))
    5 6 41 11 (by
      intro v hv hc
      have h : v = 11 ∨ v = 12 ∨ v = 13 ∨ v = 14 := by
        simp only [List.mem_range'_1] at hv
        omega
      rcases h with rfl | rfl | rfl | rfl
      · exact cover_3_4_7_8_9_10_11
      · exact cover_3_4_7_8_9_10_12
      · exact cover_3_4_7_8_9_10_13
      · exact cover_3_4_7_8_9_10_14)

private theorem cover_3_4_7_8_9_11 : ∀ T ∈ gen 6 6 42 12, Realized ([3, 4, 7, 8, 9, 11] ++ T) :=
  chunk 12 [3, 4, 7, 8, 9, 11] _
    ([
      0x2514786309ab, 0x251478630ab9, 0x2517468093ab, 0x251479630a8b, 0x25174680a3b9, 0x2514869307ab,
      0x261347589a0b, 0x2618450a73b9, 0x251863904ab7, 0x25147369a80b, 0x271386409ab5, 0x25147369ab08,
      0x2514968307ab, 0x251746809a3b, 0x2517368a04b9, 0x251496830ab7, 0x251473968a0b, 0x251478a306b9,
      0x25147396a80b, 0x251463789ab0, 0x25146378ab90, 0x25146379a8b0, 0x25146379b8a0, 0x25147389a60b,
      0x251463897ab0, 0x2514638a79b0, 0x2514638a7b90, 0x25146389ab70, 0x2514639b8a70, 0x2514689703ab,
      0x251483796a0b, 0x251468a703b9, 0x2514837a690b, 0x251748609ab3, 0x2514837b6a09, 0x25148379a60b,
      0x251738690ab4, 0x2514689a03b7, 0x2514837ab609, 0x25148379ab06, 0x251483a7960b, 0x251467a809b3,
      0x251483a7b609, 0x25148397ab06, 0x251483a7b906, 0x2514689a07b3, 0x251493a86b07, 0x2514938b7a06
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_4_7_8_9_12 : ∀ T ∈ gen 6 6 43 13, Realized ([3, 4, 7, 8, 9, 12] ++ T) :=
  chunk 12 [3, 4, 7, 8, 9, 12] _
    ([
      0x251479680a3b, 0x25147a8603b9, 0x251479a6038b, 0x251483796ab0, 0x2514837a69b0, 0x2514837a6b90,
      0x25147a69083b, 0x25148379a6b0, 0x25148379b6a0, 0x2514837b96a0, 0x2514837ab960, 0x251483a796b0,
      0x25148397ab60, 0x251483b7a690, 0x251493a86b70, 0x251493a7b680
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_4_7_8_9_13 : ∀ T ∈ gen 6 6 44 14, Realized ([3, 4, 7, 8, 9, 13] ++ T) :=
  chunk 12 [3, 4, 7, 8, 9, 13] _
    ([
      0x25148b960a73
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_4_7_8_9 : ∀ T ∈ gen 7 5 31 10, Realized ([3, 4, 7, 8, 9] ++ T) :=
  descend 12 gen (fun _ _ _ _ => rfl) (fun T => Realized ([3, 4, 7, 8, 9] ++ T))
    6 5 31 10 (by
      intro v hv hc
      have h : v = 10 ∨ v = 11 ∨ v = 12 ∨ v = 13 := by
        simp only [List.mem_range'_1] at hv
        omega
      rcases h with rfl | rfl | rfl | rfl
      · exact cover_3_4_7_8_9_10
      · exact cover_3_4_7_8_9_11
      · exact cover_3_4_7_8_9_12
      · exact cover_3_4_7_8_9_13)

private theorem cover_3_4_7_8_10 : ∀ T ∈ gen 7 5 32 11, Realized ([3, 4, 7, 8, 10] ++ T) :=
  chunk 12 [3, 4, 7, 8, 10] _
    ([
      0x2514786390ab, 0x251794603a8b, 0x25147863a0b9, 0x2514678930ab, 0x251486379a0b, 0x2514678a30b9,
      0x251964803ab7, 0x251486397a0b, 0x251467a830b9, 0x2514863a790b, 0x251467389ab0, 0x25146738ab90,
      0x25146739a8b0, 0x25146739b8a0, 0x2514689730ab, 0x251478396a0b, 0x251468a730b9, 0x2514783a690b,
      0x251468379ab0, 0x25146837ab90, 0x25147839a60b, 0x251468397ab0, 0x2514683a79b0, 0x2514683a7b90,
      0x25146839ab70, 0x2514793a860b, 0x25146938a7b0, 0x25146938b7a0, 0x25146938ab70, 0x2514693b8a70,
      0x251489367a0b, 0x2514a86370b9, 0x25148936a70b, 0x251697408ab3, 0x2514a86390b7, 0x2514973a6b08,
      0x25148a36970b, 0x25149a6380b7, 0x25148a36b709, 0x25148a369b07, 0x25148b369a07, 0x2514679a80b3,
      0x25148a396b07, 0x2514893ab607, 0x2514a8397b06, 0x25149b37a608, 0x25147968a03b, 0x251489367ab0,
      0x2514796a803b, 0x25148936a7b0, 0x25148936b7a0, 0x25148936ab70, 0x25148a3697b0, 0x25148b3679a0,
      0x25148a36b970, 0x25148a379b60, 0x2514893b7a60, 0x25149a37b860, 0x25148a7b9063
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_4_7_8_11 : ∀ T ∈ gen 7 5 33 12, Realized ([3, 4, 7, 8, 11] ++ T) :=
  chunk 12 [3, 4, 7, 8, 11] _
    ([
      0x2514789a630b, 0x25146897a3b0, 0x25146897b3a0, 0x251468a793b0, 0x25146789ab30, 0x2514678ab930,
      0x2514679a8b30, 0x2514679b8a30, 0x251469a8b370, 0x251469b8a730
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_4_7_8 : ∀ T ∈ gen 8 4 22 9, Realized ([3, 4, 7, 8] ++ T) :=
  descend 12 gen (fun _ _ _ _ => rfl) (fun T => Realized ([3, 4, 7, 8] ++ T))
    7 4 22 9 (by
      intro v hv hc
      have h : v = 9 ∨ v = 10 ∨ v = 11 := by
        simp only [List.mem_range'_1] at hv
        omega
      rcases h with rfl | rfl | rfl
      · exact cover_3_4_7_8_9
      · exact cover_3_4_7_8_10
      · exact cover_3_4_7_8_11)

private theorem cover_3_4_7_9 : ∀ T ∈ gen 8 4 23 10, Realized ([3, 4, 7, 9] ++ T) :=
  chunk 12 [3, 4, 7, 9] _
    ([
      0x2517486930ab, 0x251847369a0b, 0x2517486a30b9, 0x251894630ab7, 0x2517496830ab, 0x251647893a0b,
      0x251847a360b9, 0x2516478a390b, 0x251647839ab0, 0x25164783ab90, 0x251647a8390b, 0x251683497ab0,
      0x25164793a8b0, 0x25164793b8a0, 0x251647a39b80, 0x251648973a0b, 0x25174a8630b9, 0x251648a7390b,
      0x251748396ab0, 0x2517483a69b0, 0x25164973b8a0, 0x2516489a370b, 0x25174839a6b0, 0x25164893b7a0,
      0x25164893ab70, 0x251648a3b970, 0x2517493a86b0, 0x251649a37b80, 0x251649b37a80, 0x25164897a30b,
      0x251697480ab3, 0x251648a7930b, 0x25174869a0b3, 0x251648a7b309, 0x251648b7a309, 0x251948a370b6,
      0x251648ab7309, 0x2516489ab307, 0x2516479a8b03, 0x2516479b8a03, 0x2516489ab703, 0x2518479a603b,
      0x25164897a3b0, 0x25164897b3a0, 0x251648a793b0, 0x25164789ab30, 0x2516478ab930, 0x2516479a8b30,
      0x2516479b8a30, 0x251649a8b370, 0x251649b8a730, 0x25184a79630b, 0x2517489a63b0, 0x25174968ab30,
      0x2517496a8b30, 0x2517496b8a30, 0x25174a69b830, 0x251749b8a360
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_4_7_10 : ∀ T ∈ gen 8 4 24 11, Realized ([3, 4, 7, 10] ++ T) :=
  chunk 12 [3, 4, 7, 10] _
    ([
      0x25169a4783b0, 0x2516894a7b30, 0x2516894b7a30, 0x2516894ab730, 0x25168a4b9730
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_4_7 : ∀ T ∈ gen 9 3 14 8, Realized ([3, 4, 7] ++ T) :=
  descend 12 gen (fun _ _ _ _ => rfl) (fun T => Realized ([3, 4, 7] ++ T))
    8 3 14 8 (by
      intro v hv hc
      have h : v = 8 ∨ v = 9 ∨ v = 10 := by
        simp only [List.mem_range'_1] at hv
        omega
      rcases h with rfl | rfl | rfl
      · exact cover_3_4_7_8
      · exact cover_3_4_7_9
      · exact cover_3_4_7_10)

private theorem cover_3_4_8 : ∀ T ∈ gen 9 3 15 9, Realized ([3, 4, 8] ++ T) :=
  chunk 12 [3, 4, 8] _
    ([
      0x2617589403ab, 0x261853794a0b, 0x261758a403b9, 0x26159734a80b, 0x271458639ab0, 0x27145863ab90,
      0x261853974a0b, 0x26158a4730b9, 0x26157489a30b, 0x261753894ab0, 0x27145963a8b0, 0x2617538a4b90,
      0x2615749a830b, 0x27148539a6b0, 0x261753a84b90, 0x26158493ab70, 0x261584a3b970, 0x26157893a04b,
      0x261859730ab4, 0x2615948a370b, 0x26157849a0b3, 0x271458a36b90, 0x26159483ab70, 0x2617489a30b5,
      0x27146839ab50, 0x261594b37a80, 0x2617539a8b40, 0x2615a493b780, 0x2615948a730b, 0x26159748a0b3,
      0x261a57480b93, 0x2617893a04b5, 0x26158479ab03, 0x2615847ab903, 0x2619537a8b04, 0x261594a8b307,
      0x2615849ab703, 0x261594b8a703, 0x261579a8403b, 0x2618479a50b3, 0x26158497ab30, 0x2619537a8b40,
      0x261584a7b930, 0x2615849ab730, 0x2615a4b97380, 0x26159a4783b0, 0x2615894a7b30, 0x2615894b7a30,
      0x2615894ab730, 0x26158a4b9730, 0x261958a37b40, 0x261759b84a30, 0x261759ab4830
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_4_9 : ∀ T ∈ gen 9 3 16 10, Realized ([3, 4, 9] ++ T) :=
  chunk 12 [3, 4, 9] _
    ([
      0x271695a8b340, 0x271a853b9640
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_4 : ∀ T ∈ gen 10 2 7 5, Realized ([3, 4] ++ T) :=
  descend 12 gen (fun _ _ _ _ => rfl) (fun T => Realized ([3, 4] ++ T))
    9 2 7 5 (by
      intro v hv hc
      have h : v = 5 ∨ v = 6 ∨ v = 7 ∨ v = 8 ∨ v = 9 := by
        simp only [List.mem_range'_1] at hv
        omega
      rcases h with rfl | rfl | rfl | rfl | rfl
      · exact cover_3_4_5
      · exact cover_3_4_6
      · exact cover_3_4_7
      · exact cover_3_4_8
      · exact cover_3_4_9)

private theorem cover_3_5_6_7_8_9 : ∀ T ∈ gen 6 6 38 10, Realized ([3, 5, 6, 7, 8, 9] ++ T) :=
  chunk 12 [3, 5, 6, 7, 8, 9] _
    ([
      0x2364150789ab, 0x236415078ab9, 0x236415079a8b, 0x23641507a8b9, 0x2364150897ab, 0x236415097a8b,
      0x23641508a7b9, 0x236415089ab7, 0x23641509b8a7, 0x2345167089ab, 0x234516708ab9, 0x234516709a8b,
      0x23451670a8b9, 0x2345701869ab, 0x234570186ab9, 0x2345168097ab, 0x234570196a8b, 0x23451680a7b9,
      0x234516809ab7, 0x234570189a6b, 0x2345701a86b9, 0x234516908ab7, 0x23451690b8a7, 0x2561307849ab,
      0x256130784ab9, 0x2345186097ab, 0x256130794a8b, 0x23451860a7b9, 0x234518609ab7, 0x2461370895ab,
      0x256130974a8b, 0x24613708a5b9, 0x234517809a6b, 0x2461370a85b9, 0x256130894ab7, 0x23451780ab96,
      0x23451790a86b, 0x246137089ab5, 0x23451790ab68, 0x2345189067ab, 0x256130789a4b, 0x2461380a75b9,
      0x234518906ab7, 0x234518a0697b, 0x273401869ab5, 0x234518a06b97, 0x234518a079b6, 0x23451890b7a6,
      0x234519a07b86
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_5_6_7_8_10 : ∀ T ∈ gen 6 6 39 11, Realized ([3, 5, 6, 7, 8, 10] ++ T) :=
  chunk 12 [3, 5, 6, 7, 8, 10] _
    ([
      0x2346157089ab, 0x234615708ab9, 0x234615709a8b, 0x23461570a8b9, 0x2357140869ab, 0x235714086ab9,
      0x2346158097ab, 0x235714096a8b, 0x23461580a7b9, 0x234615809ab7, 0x235714089a6b, 0x2357140a86b9,
      0x234615908ab7, 0x23461590b8a7, 0x2346175089ab, 0x234617508ab9, 0x234617509a8b, 0x23461750a8b9,
      0x2453067819ab, 0x245306781ab9, 0x2346185097ab, 0x245306791a8b, 0x23461850a7b9, 0x234618509ab7,
      0x2346701895ab, 0x245306971a8b, 0x23467018a5b9, 0x253174809a6b, 0x2346701a85b9, 0x245306891ab7,
      0x23461950b8a7, 0x23461a50897b, 0x234670189ab5, 0x23461a508b97, 0x2346178059ab, 0x234617805ab9,
      0x2641507893ab, 0x245307961a8b, 0x26415078a3b9, 0x247138059a6b, 0x2641507a83b9, 0x245308691ab7,
      0x234617b059a8, 0x2346179085ab, 0x263157089a4b, 0x2641508a73b9, 0x253184906ab7, 0x234617a0958b,
      0x234617809ab5, 0x23461780ab95, 0x23461790a8b5, 0x23461790b8a5, 0x234619708a5b, 0x23461a8057b9,
      0x23461890a57b, 0x264150789ab3, 0x23461890b5a7, 0x234618a095b7, 0x234618a0b579, 0x23461890ab75,
      0x234619b07a85
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_5_6_7_8_11 : ∀ T ∈ gen 6 6 40 12, Realized ([3, 5, 6, 7, 8, 11] ++ T) :=
  chunk 12 [3, 5, 6, 7, 8, 11] _
    ([
      0x2357160849ab, 0x235716084ab9, 0x2348156097ab, 0x235716094a8b, 0x23481560a7b9, 0x234815609ab7,
      0x2347168059ab, 0x234716805ab9, 0x2453067891ab, 0x415370962a8b, 0x24530678a1b9, 0x234718509a6b,
      0x2453067a81b9, 0x613408592ab7, 0x234716b059a8, 0x2347169085ab, 0x235716089a4b, 0x2453068a71b9,
      0x234815906ab7, 0x234716a0958b, 0x234716809ab5, 0x23471680ab95, 0x23471690a8b5, 0x23471690b8a5,
      0x2347186095ab, 0x234719605a8b, 0x23471860a5b9, 0x2349157086ab, 0x415360789a2b, 0x2453086a71b9,
      0x253168904ab7, 0x23491570a86b, 0x234718609ab5, 0x23471860ab95, 0x234719608a5b, 0x23471a6085b9,
      0x23471960a85b, 0x245167089ab3, 0x23471960ab58, 0x23471960a8b5, 0x23471960b8a5, 0x23471a609b85,
      0x234718a0695b, 0x234718906ab5, 0x23471890a5b6, 0x234718b06a59, 0x234718b069a5, 0x234718b0a695
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_5_6_7_8_12 : ∀ T ∈ gen 6 6 41 13, Realized ([3, 5, 6, 7, 8, 12] ++ T) :=
  chunk 12 [3, 5, 6, 7, 8, 12] _
    ([
      0x2349167085ab, 0x235817069a4b, 0x2358170a64b9, 0x234916805ab7, 0x234916708a5b, 0x234817a056b9,
      0x23481a60597b, 0x245306789ab1, 0x23481a605b97, 0x234817a059b6, 0x234817a05b96, 0x234817a0695b,
      0x234817906ab5, 0x23481790a5b6, 0x234817b06a59, 0x234817b069a5, 0x234817b0a695, 0x23481a70956b,
      0x23481970a6b5, 0x23481970b6a5, 0x23481970ab56, 0x23481b70a596
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_5_6_7_8_13 : ∀ T ∈ gen 6 6 42 14, Realized ([3, 5, 6, 7, 8, 13] ++ T) :=
  chunk 12 [3, 5, 6, 7, 8, 13] _
    ([
      0x23491a7068b5, 0x23491a805b67, 0x234918b06a57
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_5_6_7_8 : ∀ T ∈ gen 7 5 29 9, Realized ([3, 5, 6, 7, 8] ++ T) :=
  descend 12 gen (fun _ _ _ _ => rfl) (fun T => Realized ([3, 5, 6, 7, 8] ++ T))
    6 5 29 9 (by
      intro v hv hc
      have h : v = 9 ∨ v = 10 ∨ v = 11 ∨ v = 12 ∨ v = 13 := by
        simp only [List.mem_range'_1] at hv
        omega
      rcases h with rfl | rfl | rfl | rfl | rfl
      · exact cover_3_5_6_7_8_9
      · exact cover_3_5_6_7_8_10
      · exact cover_3_5_6_7_8_11
      · exact cover_3_5_6_7_8_12
      · exact cover_3_5_6_7_8_13)

private theorem cover_3_5_6_7_9_10_11 : ∀ T ∈ gen 5 7 51 12, Realized ([3, 5, 6, 7, 9, 10, 11] ++ T) :=
  chunk 12 [3, 5, 6, 7, 9, 10, 11] _
    ([
      0x2367140589ab, 0x236714058ab9, 0x236714059a8b, 0x23671405a8b9, 0x2345607819ab, 0x234560781ab9,
      0x2461580397ab, 0x234560791a8b, 0x24615803a7b9, 0x246158039ab7, 0x2367140895ab, 0x234560971a8b,
      0x23671408a5b9, 0x234750819a6b, 0x2367140a85b9, 0x234560891ab7, 0x2346158a0b97, 0x2346159a078b,
      0x236714089ab5, 0x2346159b07a8
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_5_6_7_9_10_12 : ∀ T ∈ gen 5 7 52 13, Realized ([3, 5, 6, 7, 9, 10, 12] ++ T) :=
  chunk 12 [3, 5, 6, 7, 9, 10, 12] _
    ([
      0x2346175809ab, 0x234617580ab9, 0x2368140597ab, 0x234617590a8b, 0x23681405a7b9, 0x236814059ab7,
      0x2346185709ab, 0x234618570ab9, 0x2345167890ab, 0x253174960a8b, 0x23451678a0b9, 0x237518049a6b,
      0x2345167a80b9, 0x234618590ab7, 0x2345167ab089, 0x2345168970ab, 0x237516089a4b, 0x2345168a70b9,
      0x234850916ab7, 0x23451689a07b, 0x234670819ab5, 0x23451689b0a7, 0x2345169a80b7, 0x234516b970a8
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_5_6_7_9_10_13 : ∀ T ∈ gen 5 7 53 14, Realized ([3, 5, 6, 7, 9, 10, 13] ++ T) :=
  chunk 12 [3, 5, 6, 7, 9, 10, 13] _
    ([
      0x2345178690ab, 0x234619750a8b, 0x23451786a0b9, 0x2345179680ab, 0x416350789a2b, 0x2345186a70b9,
      0x234618950ab7, 0x234517a6908b, 0x234680719ab5, 0x234517a6b089, 0x234617890a5b, 0x234517a860b9,
      0x2345179a608b, 0x512647089ab3, 0x2345179b60a8, 0x23451789a0b6, 0x23451789b0a6, 0x2345179b80a6
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_5_6_7_9_10_14 : ∀ T ∈ gen 5 7 54 15, Realized ([3, 5, 6, 7, 9, 10, 14] ++ T) :=
  chunk 12 [3, 5, 6, 7, 9, 10, 14] _
    ([
      0x23451897a06b, 0x234618970ab5, 0x23451897a0b6, 0x23451897b0a6, 0x2345197b80a6, 0x2345189ab067
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_5_6_7_9_10 : ∀ T ∈ gen 6 6 40 11, Realized ([3, 5, 6, 7, 9, 10] ++ T) :=
  descend 12 gen (fun _ _ _ _ => rfl) (fun T => Realized ([3, 5, 6, 7, 9, 10] ++ T))
    5 6 40 11 (by
      intro v hv hc
      have h : v = 11 ∨ v = 12 ∨ v = 13 ∨ v = 14 := by
        simp only [List.mem_range'_1] at hv
        omega
      rcases h with rfl | rfl | rfl | rfl
      · exact cover_3_5_6_7_9_10_11
      · exact cover_3_5_6_7_9_10_12
      · exact cover_3_5_6_7_9_10_13
      · exact cover_3_5_6_7_9_10_14)

private theorem cover_3_5_6_7_9_11 : ∀ T ∈ gen 6 6 41 12, Realized ([3, 5, 6, 7, 9, 11] ++ T) :=
  chunk 12 [3, 5, 6, 7, 9, 11] _
    ([
      0x2347168509ab, 0x234716850ab9, 0x2345706891ab, 0x234716950a8b, 0x23457068a1b9, 0x238517049a6b,
      0x2345706a81b9, 0x234815690ab7, 0x234716b509a8, 0x2367180495ab, 0x234719560a8b, 0x23671804a5b9,
      0x2347185906ab, 0x234516789a0b, 0x2463085a71b9, 0x234815960ab7, 0x23451679a80b, 0x236718049ab5,
      0x23451679ab08, 0x234516897a0b, 0x234716a805b9, 0x2345168a790b, 0x246175089ab3, 0x2345168b7a09,
      0x2347168a09b5, 0x2345168ab709, 0x2345169a8b07, 0x2347186905ab, 0x234517869a0b, 0x2347186a05b9,
      0x234915860ab7, 0x234517968a0b, 0x234718a506b9, 0x23451796a80b, 0x234560789ab1, 0x23451796ab08,
      0x2347186a09b5, 0x234517a69b08, 0x23451789a60b, 0x234719680ab5, 0x23471a8509b6, 0x2345178ab609,
      0x23451789ab06, 0x2345179b8a06, 0x234518a7960b, 0x23471a8609b5, 0x23451a796b08, 0x23451897ab06,
      0x234518a7b906
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_5_6_7_9_12 : ∀ T ∈ gen 6 6 42 13, Realized ([3, 5, 6, 7, 9, 12] ++ T) :=
  chunk 12 [3, 5, 6, 7, 9, 12] _
    ([
      0x2348197506ab, 0x234819750a6b, 0x234817a605b9, 0x234a1685097b, 0x234517869ab0, 0x23451786ab90,
      0x234817a6095b, 0x234517968ab0, 0x23451796a8b0, 0x23451796b8a0, 0x234517a69b80, 0x2348179a056b,
      0x23451789a6b0, 0x23451789b6a0, 0x2345178b96a0, 0x2345178ab960, 0x234518a796b0, 0x23451897ab60,
      0x234518b7a690
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_5_6_7_9_13 : ∀ T ∈ gen 6 6 43 14, Realized ([3, 5, 6, 7, 9, 13] ++ T) :=
  chunk 12 [3, 5, 6, 7, 9, 13] _
    ([
      0x234a19680b75, 0x234b18690a57
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_5_6_7_9 : ∀ T ∈ gen 7 5 30 10, Realized ([3, 5, 6, 7, 9] ++ T) :=
  descend 12 gen (fun _ _ _ _ => rfl) (fun T => Realized ([3, 5, 6, 7, 9] ++ T))
    6 5 30 10 (by
      intro v hv hc
      have h : v = 10 ∨ v = 11 ∨ v = 12 ∨ v = 13 := by
        simp only [List.mem_range'_1] at hv
        omega
      rcases h with rfl | rfl | rfl | rfl
      · exact cover_3_5_6_7_9_10
      · exact cover_3_5_6_7_9_11
      · exact cover_3_5_6_7_9_12
      · exact cover_3_5_6_7_9_13)

private theorem cover_3_5_6_7_10_11 : ∀ T ∈ gen 6 6 42 12, Realized ([3, 5, 6, 7, 10, 11] ++ T) :=
  chunk 12 [3, 5, 6, 7, 10, 11] _
    ([
      0x2378150649ab, 0x237815064ab9, 0x2347168590ab, 0x239714056a8b, 0x23471685a0b9, 0x2347169580ab,
      0x234617589a0b, 0x2348156a70b9, 0x234860951ab7, 0x23461759a80b, 0x238617049ab5, 0x23461759ab08,
      0x2347168950ab, 0x234618579a0b, 0x2347168a50b9, 0x238619045ab7, 0x234618597a0b, 0x234716a850b9,
      0x2346185a790b, 0x253164789ab0, 0x23461578ab90, 0x23461579a8b0, 0x23461579b8a0, 0x23461958a70b,
      0x234615897ab0, 0x2346158a79b0, 0x2346158a7b90, 0x23461589ab70, 0x2346159b8a70, 0x2347196850ab,
      0x234617895a0b, 0x234718a560b9, 0x2346178a590b, 0x234750869ab1, 0x2346178b5a09, 0x234617a8590b,
      0x237915068ab4, 0x23471895a0b6, 0x2346179a5b08, 0x234617ab5809, 0x2346179a850b, 0x23471968a0b5,
      0x234617a8b509, 0x234617b8a509, 0x2346178ab905, 0x2347189a60b5, 0x23461897ab05, 0x2346189ab507
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_5_6_7_10_12 : ∀ T ∈ gen 6 6 43 13, Realized ([3, 5, 6, 7, 10, 12] ++ T) :=
  chunk 12 [3, 5, 6, 7, 10, 12] _
    ([
      0x237916085a4b, 0x23481a6750b9, 0x23481975a06b, 0x234617895ab0, 0x2346178a59b0, 0x2346178a5b90,
      0x234817a6905b, 0x234617a859b0, 0x234617a85b90, 0x2346179a5b80, 0x234617ab5890, 0x2346179a85b0,
      0x23461789ab50, 0x2346178ab950, 0x234618a79b50, 0x234618a7b950
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_5_6_7_10_13 : ∀ T ∈ gen 6 6 44 14, Realized ([3, 5, 6, 7, 10, 13] ++ T) :=
  chunk 12 [3, 5, 6, 7, 10, 13] _
    ([
      0x234a1968b075
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_5_6_7_10 : ∀ T ∈ gen 7 5 31 11, Realized ([3, 5, 6, 7, 10] ++ T) :=
  descend 12 gen (fun _ _ _ _ => rfl) (fun T => Realized ([3, 5, 6, 7, 10] ++ T))
    6 5 31 11 (by
      intro v hv hc
      have h : v = 11 ∨ v = 12 ∨ v = 13 := by
        simp only [List.mem_range'_1] at hv
        omega
      rcases h with rfl | rfl | rfl
      · exact cover_3_5_6_7_10_11
      · exact cover_3_5_6_7_10_12
      · exact cover_3_5_6_7_10_13)

private theorem cover_3_5_6_7_11 : ∀ T ∈ gen 7 5 32 12, Realized ([3, 5, 6, 7, 11] ++ T) :=
  chunk 12 [3, 5, 6, 7, 11] _
    ([
      0x23481975a60b, 0x234719685ab0, 0x2348196a570b, 0x23471869a5b0, 0x23471869b5a0, 0x2347186b95a0,
      0x23471a6958b0, 0x23471869ab50, 0x2347186ab950, 0x2347196a8b50, 0x2347196b8a50, 0x234718b96a50,
      0x23491a7b6805
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_5_6_7 : ∀ T ∈ gen 8 4 21 8, Realized ([3, 5, 6, 7] ++ T) :=
  descend 12 gen (fun _ _ _ _ => rfl) (fun T => Realized ([3, 5, 6, 7] ++ T))
    7 4 21 8 (by
      intro v hv hc
      have h : v = 8 ∨ v = 9 ∨ v = 10 ∨ v = 11 := by
        simp only [List.mem_range'_1] at hv
        omega
      rcases h with rfl | rfl | rfl | rfl
      · exact cover_3_5_6_7_8
      · exact cover_3_5_6_7_9
      · exact cover_3_5_6_7_10
      · exact cover_3_5_6_7_11)

private theorem cover_3_5_6_8_9_10_11 : ∀ T ∈ gen 5 7 52 12, Realized ([3, 5, 6, 8, 9, 10, 11] ++ T) :=
  chunk 12 [3, 5, 6, 8, 9, 10, 11] _
    ([
      0x2367145089ab, 0x236714508ab9, 0x236714509a8b, 0x23671450a8b9, 0x2356174809ab, 0x235617480ab9,
      0x2385146097ab, 0x235617490a8b, 0x23851460a7b9, 0x238514609ab7, 0x2356184709ab, 0x235618470ab9,
      0x2364157890ab, 0x235714960a8b, 0x23641578a0b9, 0x237518409a6b, 0x2364157a80b9, 0x245168390ab7,
      0x2356184a0b97, 0x2356194807ab, 0x236750189a4b, 0x2364158a70b9, 0x238514906ab7, 0x2356194a078b,
      0x236714809ab5, 0x2356194b07a8, 0x23561a4908b7, 0x23561a490b78
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_5_6_8_9_10_12 : ∀ T ∈ gen 5 7 53 13, Realized ([3, 5, 6, 8, 9, 10, 12] ++ T) :=
  chunk 12 [3, 5, 6, 8, 9, 10, 12] _
    ([
      0x2356178409ab, 0x235617840ab9, 0x2364175890ab, 0x237416950a8b, 0x23641758a0b9, 0x237480519a6b,
      0x2364175a80b9, 0x235814690ab7, 0x235617b409a8, 0x2364185790ab, 0x235619740a8b, 0x23641857a0b9,
      0x2356189407ab, 0x235640789a1b, 0x2364185a70b9, 0x235618940ab7, 0x235618a4097b, 0x236814709ab5,
      0x235618a40b97, 0x235814970a6b, 0x23561a8407b9, 0x23561a84097b, 0x267140589ab3, 0x23561a840b97,
      0x235619a408b7, 0x235619a40b78, 0x23561ab40789
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_5_6_8_9_10_13 : ∀ T ∈ gen 5 7 54 14, Realized ([3, 5, 6, 8, 9, 10, 13] ++ T) :=
  chunk 12 [3, 5, 6, 8, 9, 10, 13] _
    ([
      0x2356178904ab, 0x237518609a4b, 0x2356178a04b9, 0x235914860ab7, 0x235914780a6b, 0x235617a804b9,
      0x2356179a048b, 0x235640789ab1, 0x2356179b04a8, 0x235914a608b7, 0x235617b904a8, 0x235617a8094b,
      0x235617890ab4, 0x2356178a09b4, 0x2356178a0b94, 0x235617ab0849, 0x235617ab0894
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_5_6_8_9_10_14 : ∀ T ∈ gen 5 7 55 15, Realized ([3, 5, 6, 8, 9, 10, 14] ++ T) :=
  chunk 12 [3, 5, 6, 8, 9, 10, 14] _
    ([
      0x2356189a074b, 0x235618a709b4, 0x235618a70b94, 0x235618b709a4, 0x235618b90a47
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_5_6_8_9_10 : ∀ T ∈ gen 6 6 41 11, Realized ([3, 5, 6, 8, 9, 10] ++ T) :=
  descend 12 gen (fun _ _ _ _ => rfl) (fun T => Realized ([3, 5, 6, 8, 9, 10] ++ T))
    5 6 41 11 (by
      intro v hv hc
      have h : v = 11 ∨ v = 12 ∨ v = 13 ∨ v = 14 := by
        simp only [List.mem_range'_1] at hv
        omega
      rcases h with rfl | rfl | rfl | rfl
      · exact cover_3_5_6_8_9_10_11
      · exact cover_3_5_6_8_9_10_12
      · exact cover_3_5_6_8_9_10_13
      · exact cover_3_5_6_8_9_10_14)

private theorem cover_3_5_6_8_9_11 : ∀ T ∈ gen 6 6 42 12, Realized ([3, 5, 6, 8, 9, 11] ++ T) :=
  chunk 12 [3, 5, 6, 8, 9, 11] _
    ([
      0x2357186409ab, 0x235718640ab9, 0x2368174095ab, 0x235719640a8b, 0x23681740a5b9, 0x2358174906ab,
      0x236417589a0b, 0x2358406a71b9, 0x238416950ab7, 0x2358174a096b, 0x236817409ab5, 0x23571b6409a8,
      0x2357168904ab, 0x236418579a0b, 0x2357168a04b9, 0x235819460ab7, 0x235718940a6b, 0x235716a804b9,
      0x2357169a048b, 0x245163789ab0, 0x2357169b04a8, 0x235718a409b6, 0x235716b904a8, 0x235716a8094b,
      0x235716890ab4, 0x2357168a09b4, 0x2357168a0b94, 0x235716ab0849, 0x235716ab0894, 0x2357196804ab,
      0x235718690a4b, 0x238417a605b9, 0x2357186a094b, 0x235740869ab1, 0x2357186b0a49, 0x23571a69048b,
      0x235718690ab4, 0x2357186a09b4, 0x2357186a0b94, 0x23571b6a0489, 0x23571a69084b, 0x23841a6709b5,
      0x23571a690b48, 0x2357196a0b84, 0x23571b6a0948, 0x235719a608b4, 0x235718ab0649, 0x2357189b0a46
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_5_6_8_9_12 : ∀ T ∈ gen 6 6 43 13, Realized ([3, 5, 6, 8, 9, 12] ++ T) :=
  chunk 12 [3, 5, 6, 8, 9, 12] _
    ([
      0x235817960a4b, 0x235a178406b9, 0x235817a6094b, 0x236417895ab0, 0x235a178409b6, 0x235817b60a49,
      0x2358179a046b, 0x235817a609b4, 0x235817a60b94, 0x235817b609a4, 0x235817ab0496, 0x2358196a07b4,
      0x235817ab0649, 0x2358179b0a46, 0x2358197a0b64, 0x2358197b0a64
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_5_6_8_9_13 : ∀ T ∈ gen 6 6 44 14, Realized ([3, 5, 6, 8, 9, 13] ++ T) :=
  chunk 12 [3, 5, 6, 8, 9, 13] _
    ([
      0x23591b780a46
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_5_6_8_9 : ∀ T ∈ gen 7 5 31 10, Realized ([3, 5, 6, 8, 9] ++ T) :=
  descend 12 gen (fun _ _ _ _ => rfl) (fun T => Realized ([3, 5, 6, 8, 9] ++ T))
    6 5 31 10 (by
      intro v hv hc
      have h : v = 10 ∨ v = 11 ∨ v = 12 ∨ v = 13 := by
        simp only [List.mem_range'_1] at hv
        omega
      rcases h with rfl | rfl | rfl | rfl
      · exact cover_3_5_6_8_9_10
      · exact cover_3_5_6_8_9_11
      · exact cover_3_5_6_8_9_12
      · exact cover_3_5_6_8_9_13)

private theorem cover_3_5_6_8_10 : ∀ T ∈ gen 7 5 32 11, Realized ([3, 5, 6, 8, 10] ++ T) :=
  chunk 12 [3, 5, 6, 8, 10] _
    ([
      0x2357186490ab, 0x239615704a8b, 0x23571864a0b9, 0x2357168940ab, 0x235617849a0b, 0x2357168a40b9,
      0x238619504ab7, 0x235617948a0b, 0x235716a840b9, 0x23561794a80b, 0x235617489ab0, 0x23561748ab90,
      0x23571469a8b0, 0x23561749b8a0, 0x2357189460ab, 0x235619748a0b, 0x235718a460b9, 0x23561974a80b,
      0x235714869ab0, 0x23561847ab90, 0x23561894a70b, 0x235618497ab0, 0x23571496a8b0, 0x2356184a7b90,
      0x23561849ab70, 0x235619a4780b, 0x23571489a6b0, 0x23561948b7a0, 0x23561948ab70, 0x2356194b8a70,
      0x235618974a0b, 0x23571a8640b9, 0x23561789a40b, 0x237918406ab5, 0x23591847a0b6, 0x2356178ab409,
      0x2356179a840b, 0x23571869a0b4, 0x235617a8b409, 0x235617b8a409, 0x235617ab9408, 0x2357196a80b4,
      0x23561789ab04, 0x2356178ab904, 0x235618a79b04, 0x235618a7b904, 0x23581796a04b, 0x235618974ab0,
      0x2358197a406b, 0x23561789a4b0, 0x23561789b4a0, 0x2356178b94a0, 0x2356179a84b0, 0x2356179b84a0,
      0x2356179ab480, 0x2356179a8b40, 0x2356179b8a40, 0x2356189ab740, 0x235918ab7046
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_5_6_8_11 : ∀ T ∈ gen 7 5 33 12, Realized ([3, 5, 6, 8, 11] ++ T) :=
  chunk 12 [3, 5, 6, 8, 11] _
    ([
      0x2358197a460b, 0x23571968a4b0, 0x23571968b4a0, 0x2357196a84b0, 0x23571869ab40, 0x2357186ab940,
      0x23571b6894a0, 0x23571a69b480, 0x23571a69b840, 0x235718ab9640
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_5_6_8 : ∀ T ∈ gen 8 4 22 9, Realized ([3, 5, 6, 8] ++ T) :=
  descend 12 gen (fun _ _ _ _ => rfl) (fun T => Realized ([3, 5, 6, 8] ++ T))
    7 4 22 9 (by
      intro v hv hc
      have h : v = 9 ∨ v = 10 ∨ v = 11 := by
        simp only [List.mem_range'_1] at hv
        omega
      rcases h with rfl | rfl | rfl
      · exact cover_3_5_6_8_9
      · exact cover_3_5_6_8_10
      · exact cover_3_5_6_8_11)

private theorem cover_3_5_6_9 : ∀ T ∈ gen 8 4 23 10, Realized ([3, 5, 6, 9] ++ T) :=
  chunk 12 [3, 5, 6, 9] _
    ([
      0x2368157940ab, 0x236814759a0b, 0x2368157a40b9, 0x239618450ab7, 0x2367195840ab, 0x236914578a0b,
      0x236815a740b9, 0x23691457a80b, 0x236714859ab0, 0x23671485ab90, 0x23681495a70b, 0x236714958ab0,
      0x23671495a8b0, 0x23671495b8a0, 0x236714a59b80, 0x236814975a0b, 0x23671a8450b9, 0x23681479a50b,
      0x236714895ab0, 0x2367148a59b0, 0x2367148a5b90, 0x2368149a570b, 0x236714a859b0, 0x236714a85b90,
      0x2367149a5b80, 0x236714ab5890, 0x2367149a85b0, 0x23671489ab50, 0x2367148ab950, 0x23691478a50b,
      0x237915860ab4, 0x2369147a850b, 0x23691847a0b5, 0x236914a75b08, 0x2369148a5b07, 0x2369157a80b4,
      0x23691478ab05, 0x236914b85a07, 0x2369148a7b05, 0x236914a8b507, 0x236a1497b805, 0x23681a75904b,
      0x23691478a5b0, 0x23691478b5a0, 0x2369147a85b0, 0x2369147b85a0, 0x2369147ab580, 0x2369147a8b50,
      0x2369147b8a50, 0x236914a8b570, 0x236a148b9750, 0x236819a5740b, 0x23671a8594b0, 0x23691847ab50,
      0x2369157a8b40, 0x236718a5b940, 0x23671ab58490, 0x23671ab58940
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_5_6_10 : ∀ T ∈ gen 8 4 24 11, Realized ([3, 5, 6, 10] ++ T) :=
  chunk 12 [3, 5, 6, 10] _
    ([
      0x237a158946b0, 0x237a15689b40, 0x237a1568b940, 0x237915a6b840, 0x237915b8a460
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_5_6 : ∀ T ∈ gen 9 3 14 7, Realized ([3, 5, 6] ++ T) :=
  descend 12 gen (fun _ _ _ _ => rfl) (fun T => Realized ([3, 5, 6] ++ T))
    8 3 14 7 (by
      intro v hv hc
      have h : v = 7 ∨ v = 8 ∨ v = 9 ∨ v = 10 := by
        simp only [List.mem_range'_1] at hv
        omega
      rcases h with rfl | rfl | rfl | rfl
      · exact cover_3_5_6_7
      · exact cover_3_5_6_8
      · exact cover_3_5_6_9
      · exact cover_3_5_6_10)

private theorem cover_3_5_7_8_9_10_11 : ∀ T ∈ gen 5 7 53 12, Realized ([3, 5, 7, 8, 9, 10, 11] ++ T) :=
  chunk 12 [3, 5, 7, 8, 9, 10, 11] _
    ([
      0x2346751809ab, 0x234675180ab9, 0x2386415097ab, 0x234675190a8b, 0x23864150a7b9, 0x238641509ab7,
      0x2346851709ab, 0x234685170ab9, 0x2345671890ab, 0x234567901a8b, 0x23456718a0b9, 0x237581409a6b,
      0x2345671a80b9, 0x234685190ab7, 0x2345671ab089, 0x2345681790ab, 0x234695170a8b, 0x23456817a0b9,
      0x2345681970ab, 0x235641789a0b, 0x2345681a70b9, 0x234568901ab7, 0x23456819a07b, 0x238641709ab5,
      0x23456819b0a7, 0x234759180a6b, 0x23456a1780b9, 0x23456918a07b, 0x267145089ab3, 0x23456918b0a7,
      0x2345691a80b7, 0x23456b1790a8, 0x23456b1890a7
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_5_7_8_9_10_12 : ∀ T ∈ gen 5 7 54 13, Realized ([3, 5, 7, 8, 9, 10, 12] ++ T) :=
  chunk 12 [3, 5, 7, 8, 9, 10, 12] _
    ([
      0x2346781509ab, 0x234678150ab9, 0x2345861790ab, 0x234679150a8b, 0x23458617a0b9, 0x2345861970ab,
      0x235647089a1b, 0x2364815a70b9, 0x234586901ab7, 0x23458619a07b, 0x237841609ab5, 0x23458619b0a7,
      0x2345781960ab, 0x236851709a4b, 0x2345781a60b9, 0x234859160ab7, 0x234678190a5b, 0x23457a1680b9,
      0x23457a16908b, 0x235641789ab0, 0x23457a16b089, 0x23457819a0b6, 0x23457819b0a6, 0x23457918a06b,
      0x234679180ab5, 0x23457918a0b6, 0x23457918b0a6, 0x2345791b80a6, 0x23457a1b9068
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_5_7_8_9_10_13 : ∀ T ∈ gen 5 7 55 14, Realized ([3, 5, 7, 8, 9, 10, 13] ++ T) :=
  chunk 12 [3, 5, 7, 8, 9, 10, 13] _
    ([
      0x2345891670ab, 0x234958170a6b, 0x2345a71680b9, 0x23458916a07b, 0x235648079ab1, 0x23458916b0a7,
      0x23459718a06b, 0x234697180ab5, 0x23458a1690b7, 0x23458a16b079, 0x23458b1690a7, 0x23458a17906b,
      0x23458a1960b7, 0x23458a17b069, 0x23458a1b6079, 0x2345891ab067
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_5_7_8_9_10_14 : ∀ T ∈ gen 5 7 56 15, Realized ([3, 5, 7, 8, 9, 10, 14] ++ T) :=
  chunk 12 [3, 5, 7, 8, 9, 10, 14] _
    ([
      0x2345a81970b6, 0x2345b91680a7, 0x23459a17b086
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_5_7_8_9_10 : ∀ T ∈ gen 6 6 42 11, Realized ([3, 5, 7, 8, 9, 10] ++ T) :=
  descend 12 gen (fun _ _ _ _ => rfl) (fun T => Realized ([3, 5, 7, 8, 9, 10] ++ T))
    5 6 42 11 (by
      intro v hv hc
      have h : v = 11 ∨ v = 12 ∨ v = 13 ∨ v = 14 := by
        simp only [List.mem_range'_1] at hv
        omega
      rcases h with rfl | rfl | rfl | rfl
      · exact cover_3_5_7_8_9_10_11
      · exact cover_3_5_7_8_9_10_12
      · exact cover_3_5_7_8_9_10_13
      · exact cover_3_5_7_8_9_10_14)

private theorem cover_3_5_7_8_9_11 : ∀ T ∈ gen 6 6 43 12, Realized ([3, 5, 7, 8, 9, 11] ++ T) :=
  chunk 12 [3, 5, 7, 8, 9, 11] _
    ([
      0x2345786091ab, 0x234975160a8b, 0x23457860a1b9, 0x2347861905ab, 0x234586179a0b, 0x2347861a05b9,
      0x234869150ab7, 0x234586197a0b, 0x23486a1507b9, 0x2345861a790b, 0x234567189ab0, 0x23456718ab90,
      0x23456719a8b0, 0x23456719b8a0, 0x2347961805ab, 0x234578196a0b, 0x2348a51607b9, 0x2345781a690b,
      0x235741869ab0, 0x23456817ab90, 0x23457819a60b, 0x234568197ab0, 0x2345681a79b0, 0x2345681a7b90,
      0x23456819ab70, 0x2345791a860b, 0x23456918a7b0, 0x23456918b7a0, 0x23456918ab70, 0x2345691b8a70,
      0x234589167a0b, 0x23478a1605b9, 0x23458916a70b, 0x234789160ab5, 0x2347a81509b6, 0x2345971a6b08,
      0x23458a16970b, 0x23478a1609b5, 0x23458a16b709, 0x23458a169b07, 0x23458b169a07, 0x2347891a06b5,
      0x23458a196b07, 0x2345891ab607, 0x2345a8197b06, 0x23459b17a608
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_5_7_8_9_12 : ∀ T ∈ gen 6 6 44 13, Realized ([3, 5, 7, 8, 9, 12] ++ T) :=
  chunk 12 [3, 5, 7, 8, 9, 12] _
    ([
      0x2348a716095b, 0x234589167ab0, 0x2348971a056b, 0x23458916a7b0, 0x23458916b7a0, 0x23458916ab70,
      0x23458a1697b0, 0x23458b1679a0, 0x23458a16b970, 0x23458a179b60, 0x2345891b7a60, 0x23459a17b860
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_5_7_8_9_13 : ∀ T ∈ gen 6 6 45 14, Realized ([3, 5, 7, 8, 9, 13] ++ T) :=
  chunk 12 [3, 5, 7, 8, 9, 13] _
    ([
      0x2349a81b0675
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_5_7_8_9 : ∀ T ∈ gen 7 5 32 10, Realized ([3, 5, 7, 8, 9] ++ T) :=
  descend 12 gen (fun _ _ _ _ => rfl) (fun T => Realized ([3, 5, 7, 8, 9] ++ T))
    6 5 32 10 (by
      intro v hv hc
      have h : v = 10 ∨ v = 11 ∨ v = 12 ∨ v = 13 := by
        simp only [List.mem_range'_1] at hv
        omega
      rcases h with rfl | rfl | rfl | rfl
      · exact cover_3_5_7_8_9_10
      · exact cover_3_5_7_8_9_11
      · exact cover_3_5_7_8_9_12
      · exact cover_3_5_7_8_9_13)

private theorem cover_3_5_7_8_10 : ∀ T ∈ gen 7 5 33 11, Realized ([3, 5, 7, 8, 10] ++ T) :=
  chunk 12 [3, 5, 7, 8, 10] _
    ([
      0x2347861950ab, 0x234678159a0b, 0x2347861a50b9, 0x234968501ab7, 0x2349751860ab, 0x234679158a0b,
      0x2347a61580b9, 0x23467915a80b, 0x234675809ab1, 0x23468517ab90, 0x23467a15890b, 0x234685197ab0,
      0x2346851a79b0, 0x2346851a7b90, 0x23468519ab70, 0x234679185a0b, 0x2347a61850b9, 0x23467819a50b,
      0x234695178ab0, 0x23469517a8b0, 0x23469517b8a0, 0x23467a19580b, 0x23469518a7b0, 0x23469518b7a0,
      0x23469518ab70, 0x2346951b8a70, 0x2346a51897b0, 0x2346a5197b80, 0x2346a518b970, 0x23469718a50b,
      0x234758906ab1, 0x2346891a570b, 0x23478916a0b5, 0x2346a7195b08, 0x2346891a5b07, 0x23478a1690b5,
      0x23469718ab05, 0x2346b71a5908, 0x2346891a7b05, 0x23468a17b905, 0x23469a17b805, 0x2348971a605b,
      0x23469718a5b0, 0x2346a8157b90, 0x2346891a57b0, 0x2346a7195b80, 0x2346891b5a70, 0x23468a195b70,
      0x23468a1b5790, 0x2346891ab750, 0x23469b17a850
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_5_7_8_11 : ∀ T ∈ gen 7 5 34 12, Realized ([3, 5, 7, 8, 11] ++ T) :=
  chunk 12 [3, 5, 7, 8, 11] _
    ([
      0x2348a719560b, 0x23478a1695b0, 0x23478916ab50, 0x2347891a5b60, 0x23478b16a590, 0x23478b169a50,
      0x23478b1a6950
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_5_7_8 : ∀ T ∈ gen 8 4 23 9, Realized ([3, 5, 7, 8] ++ T) :=
  descend 12 gen (fun _ _ _ _ => rfl) (fun T => Realized ([3, 5, 7, 8] ++ T))
    7 4 23 9 (by
      intro v hv hc
      have h : v = 9 ∨ v = 10 ∨ v = 11 := by
        simp only [List.mem_range'_1] at hv
        omega
      rcases h with rfl | rfl | rfl
      · exact cover_3_5_7_8_9
      · exact cover_3_5_7_8_10
      · exact cover_3_5_7_8_11)

private theorem cover_3_5_7_9 : ∀ T ∈ gen 8 4 24 10, Realized ([3, 5, 7, 9] ++ T) :=
  chunk 12 [3, 5, 7, 9] _
    ([
      0x2347869150ab, 0x234578691a0b, 0x234786a150b9, 0x2345786a190b, 0x234685719ab0, 0x2345786b1a09,
      0x234579681a0b, 0x23478a5160b9, 0x234586a7190b, 0x234567891ab0, 0x2345678a19b0, 0x2345678a1b90,
      0x23457a69180b, 0x234567a819b0, 0x234567a81b90, 0x2345679a1b80, 0x234567ab1890, 0x23457a86190b,
      0x234568971ab0, 0x234579a6180b, 0x234568a719b0, 0x234568a71b90, 0x234568b719a0, 0x2345689a17b0,
      0x2345689b17a0, 0x2345689b1a70, 0x234569a81b70, 0x23456b971a80, 0x2345897a160b, 0x23456897a0b1,
      0x2345b7861a09, 0x234568a790b1, 0x234589a61b07, 0x234589b61a07, 0x234597a81b06, 0x23458b961a07,
      0x23458b971a06, 0x23459a8b1706, 0x23458a79601b, 0x2345897a16b0, 0x2345a7961b80, 0x2345897a1b60,
      0x2345897b1a60, 0x234597b81a60, 0x234589ab1670, 0x23458a7961b0, 0x234589b671a0, 0x2345a796b180,
      0x2345897ab160, 0x23458a7b9160
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_5_7_10 : ∀ T ∈ gen 8 4 25 11, Realized ([3, 5, 7, 10] ++ T) :=
  chunk 12 [3, 5, 7, 10] _
    ([
      0x234679a85b01, 0x2346897ab150, 0x234689ab5170
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_5_7 : ∀ T ∈ gen 9 3 15 8, Realized ([3, 5, 7] ++ T) :=
  descend 12 gen (fun _ _ _ _ => rfl) (fun T => Realized ([3, 5, 7] ++ T))
    8 3 15 8 (by
      intro v hv hc
      have h : v = 8 ∨ v = 9 ∨ v = 10 := by
        simp only [List.mem_range'_1] at hv
        omega
      rcases h with rfl | rfl | rfl
      · exact cover_3_5_7_8
      · exact cover_3_5_7_9
      · exact cover_3_5_7_10)

private theorem cover_3_5_8 : ∀ T ∈ gen 9 3 16 9, Realized ([3, 5, 8] ++ T) :=
  chunk 12 [3, 5, 8] _
    ([
      0x2357968140ab, 0x235847961a0b, 0x23586a7140b9, 0x23574869a01b, 0x235748691ab0, 0x23679415a8b0,
      0x2357486a1b90, 0x23574968a01b, 0x235749681ab0, 0x2358496a170b, 0x23564789a1b0, 0x235864a70b91,
      0x23864915ab70, 0x23574a6918b0, 0x23678419ab50, 0x2356479ab180, 0x2358497a160b, 0x23564897a1b0,
      0x23574a861b90, 0x235749a618b0, 0x23675819ab40, 0x235648b7a190, 0x2357489a1b60, 0x235648ab7190,
      0x235649a8b170, 0x23594a86170b, 0x2357489a60b1, 0x23564897ab01, 0x235648a79b01, 0x235648a7b901,
      0x2356489ab701, 0x235649b8a701, 0x23594a8617b0, 0x23594a861b70, 0x235b47961a80, 0x235948b71a60,
      0x235948ab1670, 0x23584a796b01, 0x23594a86b170, 0x235948b7a160, 0x23568a79b140, 0x23568a7b9140
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_5_9 : ∀ T ∈ gen 9 3 17 10, Realized ([3, 5, 9] ++ T) :=
  chunk 12 [3, 5, 9] _
    ([
      0x236958ab7140
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_5 : ∀ T ∈ gen 10 2 8 6, Realized ([3, 5] ++ T) :=
  descend 12 gen (fun _ _ _ _ => rfl) (fun T => Realized ([3, 5] ++ T))
    9 2 8 6 (by
      intro v hv hc
      have h : v = 6 ∨ v = 7 ∨ v = 8 ∨ v = 9 := by
        simp only [List.mem_range'_1] at hv
        omega
      rcases h with rfl | rfl | rfl | rfl
      · exact cover_3_5_6
      · exact cover_3_5_7
      · exact cover_3_5_8
      · exact cover_3_5_9)

private theorem cover_3_6_7_8_9_10_11 : ∀ T ∈ gen 5 7 54 12, Realized ([3, 6, 7, 8, 9, 10, 11] ++ T) :=
  chunk 12 [3, 6, 7, 8, 9, 10, 11] _
    ([
      0x2463758019ab, 0x246375801ab9, 0x2456730891ab, 0x246375901a8b, 0x24567308a1b9, 0x248571309a6b,
      0x2456730a81b9, 0x248356190ab7, 0x2483561a0b97, 0x2473681509ab, 0x247368150ab9, 0x2453678190ab,
      0x247369150a8b, 0x24536781a0b9, 0x2456830971ab, 0x246357189a0b, 0x2456830a71b9, 0x246385901ab7,
      0x24635719a80b, 0x246781309ab5, 0x24678130ab95, 0x2647138950ab, 0x275314869a0b, 0x2647138a50b9,
      0x248359160ab7, 0x246358197a0b, 0x264713a850b9, 0x27531496a80b, 0x517463089ab2, 0x28356170ab94,
      0x24679130a8b5, 0x2473681a0b95, 0x27531489a60b, 0x286415097ab3, 0x24675190a8b3, 0x2864150a7b93,
      0x28641509ab73, 0x24536ab18097
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_6_7_8_9_10_12 : ∀ T ∈ gen 5 7 55 13, Realized ([3, 6, 7, 8, 9, 10, 12] ++ T) :=
  chunk 12 [3, 6, 7, 8, 9, 10, 12] _
    ([
      0x2463781590ab, 0x247396150a8b, 0x24637815a0b9, 0x2635718940ab, 0x253647809a1b, 0x2635718a40b9,
      0x246389501ab7, 0x245683097a1b, 0x263571a840b9, 0x25364790a81b, 0x246357189ab0, 0x24635718ab90,
      0x24635719a8b0, 0x2463571a8b90, 0x2453789160ab, 0x274630895a1b, 0x264813a750b9, 0x24635970a81b,
      0x246358179ab0, 0x24635817ab90, 0x24753809a61b, 0x246358197ab0, 0x24753196a8b0, 0x2463581a7b90,
      0x24635819ab70, 0x24537a81906b, 0x24753189a6b0, 0x263851a70b94, 0x24635918ab70, 0x245379b1a068
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_6_7_8_9_10_13 : ∀ T ∈ gen 5 7 56 14, Realized ([3, 6, 7, 8, 9, 10, 13] ++ T) :=
  chunk 12 [3, 6, 7, 8, 9, 10, 13] _
    ([
      0x247389160a5b, 0x2453a86170b9, 0x25641789a03b, 0x247538096ab1, 0x24569307a8b1, 0x2475380a6b91,
      0x24538a71906b, 0x24753809a6b1, 0x253648a07b91, 0x24569308ab71, 0x24538b71a096, 0x245389a170b6,
      0x27463089ab51, 0x24538ab16097
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_6_7_8_9_10_14 : ∀ T ∈ gen 5 7 57 15, Realized ([3, 6, 7, 8, 9, 10, 14] ++ T) :=
  chunk 12 [3, 6, 7, 8, 9, 10, 14] _
    ([
      0x2473a8190b56, 0x24539a81b067
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_6_7_8_9_10 : ∀ T ∈ gen 6 6 43 11, Realized ([3, 6, 7, 8, 9, 10] ++ T) :=
  descend 12 gen (fun _ _ _ _ => rfl) (fun T => Realized ([3, 6, 7, 8, 9, 10] ++ T))
    5 6 43 11 (by
      intro v hv hc
      have h : v = 11 ∨ v = 12 ∨ v = 13 ∨ v = 14 := by
        simp only [List.mem_range'_1] at hv
        omega
      rcases h with rfl | rfl | rfl | rfl
      · exact cover_3_6_7_8_9_10_11
      · exact cover_3_6_7_8_9_10_12
      · exact cover_3_6_7_8_9_10_13
      · exact cover_3_6_7_8_9_10_14)

private theorem cover_3_6_7_8_9_11 : ∀ T ∈ gen 6 6 44 12, Realized ([3, 6, 7, 8, 9, 11] ++ T) :=
  chunk 12 [3, 6, 7, 8, 9, 11] _
    ([
      0x2453786901ab, 0x246378159a0b, 0x2453786a01b9, 0x249368150ab7, 0x2453796801ab, 0x245367890a1b,
      0x256830a741b9, 0x24537961a80b, 0x245367819ab0, 0x24536781ab90, 0x27348159a60b, 0x246385197ab0,
      0x24536791a8b0, 0x2463851a7b90, 0x24638519ab70, 0x245378916a0b, 0x24537a8601b9, 0x26357189a40b,
      0x253748196ab0, 0x24639517a8b0, 0x2537481a6b90, 0x245378a1960b, 0x25374819a6b0, 0x245368a17b90,
      0x24639518ab70, 0x245368a1b970, 0x245369a178b0, 0x26471389ab50, 0x245369b17a80, 0x24639718a50b,
      0x245368970ab1, 0x2453a861970b, 0x24673809a5b1, 0x245368a70b91, 0x24639580ab71, 0x2453689a07b1,
      0x24673809ab51, 0x24538a71b906, 0x245389a17b06, 0x245389a1b607, 0x24539a81b706
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_6_7_8_9_12 : ∀ T ∈ gen 6 6 45 13, Realized ([3, 6, 7, 8, 9, 12] ++ T) :=
  chunk 12 [3, 6, 7, 8, 9, 12] _
    ([
      0x2453897a061b, 0x24639718a5b0, 0x2453a8617b90, 0x2453a86197b0, 0x27531869ab40, 0x245397b16a80,
      0x24538a719b60, 0x24538a71b960, 0x245389b17a60, 0x24539b81a670
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_6_7_8_9 : ∀ T ∈ gen 7 5 33 10, Realized ([3, 6, 7, 8, 9] ++ T) :=
  descend 12 gen (fun _ _ _ _ => rfl) (fun T => Realized ([3, 6, 7, 8, 9] ++ T))
    6 5 33 10 (by
      intro v hv hc
      have h : v = 10 ∨ v = 11 ∨ v = 12 := by
        simp only [List.mem_range'_1] at hv
        omega
      rcases h with rfl | rfl | rfl
      · exact cover_3_6_7_8_9_10
      · exact cover_3_6_7_8_9_11
      · exact cover_3_6_7_8_9_12)

private theorem cover_3_6_7_8_10 : ∀ T ∈ gen 7 5 34 11, Realized ([3, 6, 7, 8, 10] ++ T) :=
  chunk 12 [3, 6, 7, 8, 10] _
    ([
      0x2493671850ab, 0x245378691a0b, 0x247386a051b9, 0x24739615a80b, 0x247368159ab0, 0x24736815ab90,
      0x245379681a0b, 0x24837a1560b9, 0x24536789a01b, 0x263751894ab0, 0x24736915a8b0, 0x2637518a4b90,
      0x24537a69180b, 0x24738519a6b0, 0x263751a84b90, 0x24568193ab70, 0x245367ab1890, 0x24536897a01b,
      0x245368971ab0, 0x245379a6180b, 0x26471839a5b0, 0x245368a71b90, 0x24569183ab70, 0x2453689a17b0,
      0x26471839ab50, 0x2453689b1a70, 0x245369a81b70, 0x24536b971a80, 0x2453897a160b, 0x24536897a0b1,
      0x24835a706b91, 0x245368a790b1, 0x25741869ab03, 0x245389b61a07, 0x245397a81b06, 0x24538b961a07,
      0x24538b971a06, 0x24539a8b1706, 0x24538a79601b, 0x2453897a16b0, 0x24738916ab50, 0x2453897a1b60,
      0x2453897b1a60, 0x245397b81a60, 0x245389ab1670
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_6_7_8_11 : ∀ T ∈ gen 7 5 35 12, Realized ([3, 6, 7, 8, 11] ++ T) :=
  chunk 12 [3, 6, 7, 8, 11] _
    ([
      0x24538a7961b0, 0x2453789a6b01, 0x2453a796b180, 0x2453897ab160, 0x24538a7b9160
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_6_7_8 : ∀ T ∈ gen 8 4 24 9, Realized ([3, 6, 7, 8] ++ T) :=
  descend 12 gen (fun _ _ _ _ => rfl) (fun T => Realized ([3, 6, 7, 8] ++ T))
    7 4 24 9 (by
      intro v hv hc
      have h : v = 9 ∨ v = 10 ∨ v = 11 := by
        simp only [List.mem_range'_1] at hv
        omega
      rcases h with rfl | rfl | rfl
      · exact cover_3_6_7_8_9
      · exact cover_3_6_7_8_10
      · exact cover_3_6_7_8_11)

private theorem cover_3_6_7_9 : ∀ T ∈ gen 8 4 25 10, Realized ([3, 6, 7, 9] ++ T) :=
  chunk 12 [3, 6, 7, 9] _
    ([
      0x2483975160ab, 0x246378951a0b, 0x24837a6150b9, 0x24638579a01b, 0x247368590ab1, 0x24739561a8b0,
      0x2473685a0b91, 0x24638597a01b, 0x246385971ab0, 0x246379a5180b, 0x24637589a0b1, 0x258613a74b90,
      0x24835961ab70, 0x2463859a17b0, 0x24678139ab50, 0x2463579ab180, 0x2463789a150b, 0x24635897a1b0,
      0x2463a5781b90, 0x2463958a17b0, 0x25671839ab40, 0x246358b7a190, 0x246395a81b70, 0x246358ab7190,
      0x246359a8b170, 0x24638a79150b, 0x2463958a70b1, 0x24635897ab01, 0x246358a79b01, 0x246358a7b901,
      0x2463589ab701, 0x246359b8a701, 0x24638a7915b0, 0x2463897a1b50, 0x2463897b1a50, 0x24639b851a70,
      0x24638b7a1950, 0x246379a85b01, 0x2463897ab150, 0x246389ab5170
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_6_7_10 : ∀ T ∈ gen 8 4 26 11, Realized ([3, 6, 7, 10] ++ T) :=
  chunk 12 [3, 6, 7, 10] _
    ([
      0x247389a6b150, 0x247389b6a150
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_6_7 : ∀ T ∈ gen 9 3 16 8, Realized ([3, 6, 7] ++ T) :=
  descend 12 gen (fun _ _ _ _ => rfl) (fun T => Realized ([3, 6, 7] ++ T))
    8 3 16 8 (by
      intro v hv hc
      have h : v = 8 ∨ v = 9 ∨ v = 10 := by
        simp only [List.mem_range'_1] at hv
        omega
      rcases h with rfl | rfl | rfl
      · exact cover_3_6_7_8
      · exact cover_3_6_7_9
      · exact cover_3_6_7_10)

private theorem cover_3_6_8 : ∀ T ∈ gen 9 3 17 9, Realized ([3, 6, 8] ++ T) :=
  chunk 12 [3, 6, 8] _
    ([
      0x245893671a0b, 0x2457a86130b9, 0x24578396a01b, 0x245678930ab1, 0x2458936a170b, 0x24673859a0b1,
      0x246738a51b90, 0x24869315ab70, 0x2459738a160b, 0x24568397a1b0, 0x24578a316b90, 0x245683a791b0,
      0x24567389ab01, 0x245683b7a190, 0x2456739a8b01, 0x245683ab7190, 0x2458a379160b, 0x2456938a71b0,
      0x24567891ab03, 0x2457938a1b60, 0x245693a7b180, 0x245693a8b170, 0x2456a3b97180, 0x245793a860b1,
      0x2456938a7b01, 0x2456938b7a01, 0x2456938ab701, 0x245693b8a701, 0x245a83971b60, 0x245b93681a70,
      0x2459a37b1860, 0x245a8397b160, 0x2459b37a6180, 0x245689ab7130
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_6_9 : ∀ T ∈ gen 9 3 18 10, Realized ([3, 6, 9] ++ T) :=
  chunk 12 [3, 6, 9] _
    ([
      0x24695b8a7130
    ].map readRow)
    (by decide +kernel)

private theorem cover_3_6 : ∀ T ∈ gen 10 2 9 7, Realized ([3, 6] ++ T) :=
  descend 12 gen (fun _ _ _ _ => rfl) (fun T => Realized ([3, 6] ++ T))
    9 2 9 7 (by
      intro v hv hc
      have h : v = 7 ∨ v = 8 ∨ v = 9 := by
        simp only [List.mem_range'_1] at hv
        omega
      rcases h with rfl | rfl | rfl
      · exact cover_3_6_7
      · exact cover_3_6_8
      · exact cover_3_6_9)

private theorem cover_3_7 : ∀ T ∈ gen 10 2 10 8, Realized ([3, 7] ++ T) :=
  chunk 12 [3, 7] _
    ([
      0x25648973a01b, 0x257496830ab1, 0x2564789a130b, 0x25746891a3b0, 0x25863a714b90, 0x2753964a80b1,
      0x25647839ab01, 0x2564783ab901, 0x256479a8130b, 0x2753849a61b0, 0x25683497ab01, 0x2564793a8b01,
      0x256834a7b901, 0x2568349ab701, 0x25649a8317b0, 0x2564789a1b03, 0x25863a71b940, 0x2864915ab703,
      0x25649b38a170, 0x257493a86b01, 0x2746389ab501, 0x25649b37a801, 0x256479a8b031, 0x25648ab71930,
      0x256489ab7130, 0x25748ab96130
    ].map readRow)
    (by decide +kernel)

private theorem cover_3 : ∀ T ∈ gen 11 1 3 4, Realized ([3] ++ T) :=
  descend 12 gen (fun _ _ _ _ => rfl) (fun T => Realized ([3] ++ T))
    10 1 3 4 (by
      intro v hv hc
      have h : v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 := by
        simp only [List.mem_range'_1] at hv
        omega
      rcases h with rfl | rfl | rfl | rfl
      · exact cover_3_4
      · exact cover_3_5
      · exact cover_3_6
      · exact cover_3_7)

theorem cover : ∀ T ∈ gen 12 0 0 0, Selected ([] ++ T) → Realized ([] ++ T) :=
  descend 12 gen (fun _ _ _ _ => rfl) (fun T => Selected ([] ++ T) → Realized ([] ++ T))
    11 0 0 0 (by
      intro v hv hc
      have h : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 := by
        simp only [List.mem_range'_1] at hv
        omega
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact by omega
      · exact by intro T _ a; simp [Selected] at a
      · exact by intro T _ a; simp [Selected] at a
      · exact fun T ht _ => cover_3 T ht
      · exact by intro T _ a; simp [Selected] at a
      · exact by intro T _ a; simp [Selected] at a
      · exact by intro T _ a; simp [Selected] at a)

end OMA.P_binary_xrays_of_permutations_score_sequences_R1_H1_R1_H2_R1_H4

open OMA.P_binary_xrays_of_permutations_score_sequences_R1_H1_R1_H2_R1_H4
open OMA.R_binary_xrays_of_permutations_score_sequences_R1_H1_R1_H2_R1

theorem OMA.solution : OMA.R_binary_xrays_of_permutations_score_sequences_R1_H1_R1_H2_R1.H4 := by
  intro x hx ha
  refine surj_of_check_pre 12 (by decide) gen (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
    Selected cover x hx ?_
  unfold Selected
  rw [(head_ofFn12 x).1, ha]
  rfl
