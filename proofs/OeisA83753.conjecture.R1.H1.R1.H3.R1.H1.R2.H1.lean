import OMAReductions.R_OeisA83753_conjecture_R1_H1_R1_H3_R1_H1_R2
import Mathlib.Data.Nat.Digits.Lemmas

/-
# Eight digit comparisons suffice through exponent 2047

Credit: @retiredrats
Source: https://oeis.org/A083753
All 305578 powers in this box (all odd exponents, primality
not required) have a mismatched pair among the outermost eight.
A 13-digit integer per base suggests the decimal length. Each
estimate is certified by the two exact inequalities in rejects.
The check never relies on floating point arithmetic.
-/
namespace MirrorTest
def mismatch (n k : ℕ) : ℕ → Bool :=
  Nat.rec false (fun i prev =>
    prev || (decide (i ≤ k) && (n / 10^i % 10 != n / 10^(k-i) % 10)))

def rejects (a x p : ℕ) : Bool :=
  let k := a * p / 1000000000000
  let n := x^p
  decide (10^k ≤ n) && decide (n < 10^(k+1)) && mismatch n k 8

def scan (x a : ℕ) : ℕ → Bool :=
  Nat.rec true (fun j prev => prev && rejects a x (2*j+5))

def chunk (x : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (fun _ => true) (fun j prev data =>
    scan (x+j) (data % 10000000000000) 1022 && prev (data/10000000000000))

open Nat

theorem pair (n k : ℕ) (len : (digits 10 n).length = k+1)
    (h : digits 10 n = (digits 10 n).reverse) (i : ℕ) (hi : i ≤ k) :
    n/10^i%10 = n/10^(k-i)%10 := by
  rw [← getD_digits n i (by decide : 2 ≤ 10), ← getD_digits n (k-i) (by decide : 2 ≤ 10)]
  have z : i < (digits 10 n).reverse.length := by simp only [List.length_reverse];omega
  conv => lhs; rw [h]
  simp only [List.getD, List.getElem?_eq_getElem z, Option.getD_some, List.getElem_reverse]
  rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
  congr 1
  omega


theorem no_mismatch (n k : ℕ) (len : (digits 10 n).length = k+1)
    (h : digits 10 n = (digits 10 n).reverse) (m : ℕ) :
    mismatch n k m = false := by
  induction m with
  | zero => rfl
  | succ i ih =>
    change (mismatch n k i || (decide (i ≤ k) &&
      (n / 10^i % 10 != n / 10^(k-i) % 10))) = false
    rw [ih]
    by_cases hi : i ≤ k
    · simp [pair n k len h i hi]
    · simp [hi]

theorem reject_sound {a x p : ℕ} (ok : rejects a x p = true) :
    ¬ OeisA83753.IsDecimalPalindrome (x^p) := by
  intro h
  let n := x^p
  let k := a * p / 1000000000000
  change (decide (10^k ≤ n) && decide (n < 10^(k+1)) && mismatch n k 8) = true at ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  have c := (Nat.lt_digits_length_iff (by decide : 1 < 10) n).mpr ok.1.1
  have d := (Nat.digits_length_le_iff (by decide : 1 < 10) n).mpr ok.1.2
  have b := no_mismatch n k (by omega) h 8
  exact Bool.false_ne_true (b.symm.trans ok.2)

theorem scan_sound {x a j u : ℕ} (ok : scan x a u = true) (hi : j < u) :
    ¬ OeisA83753.IsDecimalPalindrome (x^(2*j+5)) := by
  induction u with
  | zero => omega
  | succ t ih =>
    change (scan x a t && rejects a x (2*t+5)) = true at ok
    rw [Bool.and_eq_true] at ok
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h|h
    · exact ih ok.1 h
    · subst j; exact reject_sound ok.2

def safe (x : ℕ) : Prop :=
  ∀ j : ℕ, j < 1022 → ¬ OeisA83753.IsDecimalPalindrome (x^(2*j+5))

def band (l u : ℕ) : Prop :=
  ∀ x : ℕ, l ≤ x → x < u → safe x

theorem chunk_sound (l w data : ℕ) (ok : chunk l w data = true) : band l (l+w) := by
  induction w generalizing data with
  | zero => intro x lo hi;omega
  | succ u ih =>
    change (scan (l+u) (data%10000000000000) 1022 &&
      chunk l u (data/10000000000000)) = true at ok
    rw [Bool.and_eq_true] at ok
    intro x lo hi
    rcases Nat.lt_or_eq_of_le (show x ≤ l+u by omega) with h|h
    · exact ih _ ok.2 x lo h
    · subst x; intro j hj; exact scan_sound ok.1 hj

theorem join {l m u : ℕ} (a : band l m) (b : band m u) : band l u := by
  intro x lo hi
  rcases lt_or_ge x m with h|h
  · exact a x lo h
  · exact b x h hi

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 9000 in
theorem check2 : band 2 8 :=
  chunk_sound 2 6 30102999566304771212547190602059991327069897000433607781512503830845098040014 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 9000 in
theorem check8 : band 8 14 :=
  chunk_sound 8 6 90308998699109542425094391000000000000104139268515810791812460471113943352306 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 9000 in
theorem check14 : band 14 20 :=
  chunk_sound 14 6 114612803567811760912590551204119982655123044892137812552725051031278753600952 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 9000 in
theorem check20 : band 20 26 :=
  chunk_sound 20 6 130102999566313222192947331342422680822136172783601713802112417111397940008672 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 9000 in
theorem check26 : band 26 32 :=
  chunk_sound 26 6 141497334797014313637641581447158031342146239799789814771212547191491361693834 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 9000 in
theorem check32 : band 32 38 :=
  chunk_sound 32 6 150514997831915185139398771531478917042154406804435015563025007671568201724066 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 9000 in
theorem check38 : band 38 44 :=
  chunk_sound 38 6 157978359661615910646070261602059991327161278385671916232492903971633468455579 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 9000 in
theorem check44 : band 44 50 :=
  chunk_sound 44 6 164345267648616532125137751662757831681167209785793516812412373751690196080028 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 9000 in
theorem check50 : band 50 56 :=
  chunk_sound 50 6 169897000433617075701760971716003343634172427586960017323937598221740362689494 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 9000 in
theorem check56 : band 56 62 :=
  chunk_sound 56 6 174818802700617558748556721763427993562177085201164217781512503831785329835010 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 9000 in
theorem check62 : band 62 68 :=
  chunk_sound 62 6 179239168949817993405494531806179973983181291335664218195439355411826074802700 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 9000 in
theorem check68 : band 68 74 :=
  chunk_sound 68 6 183250891270618388490907371845098040014185125834871918573324964311863322860120 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 9000 in
theorem check74 : band 74 80 :=
  chunk_sound 74 6 186923171973018750612633911880813592280188649072517218920946026901897627091290 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 9000 in
theorem check80 : band 80 86 :=
  chunk_sound 80 6 190308998699119084850188781913813852383191907809237619242792860611929418925714 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 9000 in
theorem check86 : band 86 92 :=
  chunk_sound 86 6 193449845124319395192526181944482672150194939000664419542425094391959041392321 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 9000 in
theorem check92 : band 92 98 :=
  chunk_sound 92 6 196378782734519684829485531973127853599197772360528819822712330391986771734266 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 9000 in
theorem check98 : band 98 104 :=
  chunk_sound 98 6 199122607569219956351945972000000000000200432137378220086001717612012837224705 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 9000 in
theorem check104 : band 104 110 :=
  chunk_sound 104 6 201703333929820211892990692025305865264202938377768520334237554862037426497940 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 9000 in
theorem check110 : band 110 116 :=
  chunk_sound 110 6 204139268515820453229787862049218022670205307844348320569048513362060697840353 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 9000 in
theorem check116 : band 116 122 :=
  chunk_sound 116 6 206445798922620681858617462071882007306207554696139220791812460472082785370316 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 9000 in
theorem check122 : band 122 128 :=
  chunk_sound 122 6 208635983067420899051114392093421685162209691001300821003705451172103803720955 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 9000 in
theorem check128 : band 128 134 :=
  chunk_sound 128 6 210720996964721105897102992113943352306211727129565521205739312052123851640967 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 9000 in
theorem check134 : band 134 140 :=
  chunk_sound 134 6 212710479836421303337684952133538908370213672056715621398790864012143014800254 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 9000 in
theorem check140 : band 140 146 :=
  chunk_sound 140 6 214612803567821492191126552152288344383215533603746521583624920952161368002234 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 9000 in
theorem check146 : band 146 152 :=
  chunk_sound 146 6 216435285578421673173347482170261715394217318626841221760912590552178976947293 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 9000 in
theorem check152 : band 152 158 :=
  chunk_sound 152 6 218184358794421846914308172187520720836219033169817021931245983542195899652409 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 9000 in
theorem check158 : band 158 164 :=
  chunk_sound 158 6 219865708695422013971243202204119982655220682587603122095150145422212187604403 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 9000 in
theorem check164 : band 164 170 :=
  chunk_sound 164 6 221484384804722174839442132220108088040222271647114722253092817252227886704613 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 9000 in
theorem check170 : band 170 176 :=
  chunk_sound 170 6 223044892137822329961103922235528446907223804610312822405492482822243038048686 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 9000 in
theorem check176 : band 176 182 :=
  chunk_sound 176 6 224551266781422479732663612250420002308225285303097922552725051032257678574869 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 9000 in
theorem check182 : band 182 188 :=
  chunk_sound 182 6 226007138798522624510897302264817823009226717172840322695129442172271841606536 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 9000 in
theorem check188 : band 188 194 :=
  chunk_sound 188 6 227415784926322764618041732278753600952228103336724722833012287032285557309007 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 9000 in
theorem check194 : band 194 200 :=
  chunk_sound 194 6 228780172993022900346113622292256071356229446622616122966651902612298853076409 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 9000 in
theorem check200 : band 200 206 :=
  chunk_sound 200 6 230102999566323031960574202305351369446230749603791323096301674252311753861055 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 9000 in
theorem check206 : band 206 212 :=
  chunk_sound 206 6 231386722036923159703454562318063334962232014628611123222192947332324282455297 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 9000 in
theorem check212 : band 212 218 :=
  chunk_sound 212 6 232633586092823283796034382330413773349233243845991523344537511502336459733848 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 9000 in
theorem check218 : band 218 224 :=
  chunk_sound 218 6 233845649360423404441148402342422680822234439227368523463529744502348304863048 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 9000 in
theorem check224 : band 224 230 :=
  chunk_sound 224 6 235024801833423521825181112354108439147235602585719323579348470002359835482339 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 9000 in
theorem check230 : band 230 236 :=
  chunk_sound 230 6 236172783601723636119798922365487984890236735592102623692158574102371067862271 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 9000 in
theorem check236 : band 236 242 :=
  chunk_sound 236 6 237291200297023747483460102376576957056237839790094823802112417112382017042574 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 9000 in
theorem check242 : band 242 248 :=
  chunk_sound 242 6 238381536598023856062735982387389826338238916608436423909351071032392696953259 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 9000 in
theorem check248 : band 248 254 :=
  chunk_sound 248 6 239445168082623961993470952397940008672239967372148124014005407812403120521175 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 9000 in
theorem check254 : band 254 260 :=
  chunk_sound 254 6 240483371661924065401804332408239965311240993312333124116197059632413299764081 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 9000 in
theorem check260 : band 260 266 :=
  chunk_sound 260 6 241497334797024166405073382418301291319241995574848924216039268692423245873936 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 9000 in
theorem check266 : band 266 272 :=
  chunk_sound 266 6 242488163663124265112613642428134794028242975228000224313637641582432969290874 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 9000 in
theorem check272 : band 272 278 :=
  chunk_sound 272 6 243456890403424361626470402437750562820243933269383024409090820652442479769064 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 9000 in
theorem check278 : band 278 284 :=
  chunk_sound 278 6 244404479591824456042032732447158031342244870631990524502491083192451786435524 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 9000 in
theorem check284 : band 284 290 :=
  chunk_sound 284 6 245331834004724548448600082456366033129245788189673324593924877592460897842756 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 9000 in
theorem check290 : band 290 296 :=
  chunk_sound 290 6 246239799789824638929889852465382851448246686762035424683473304122469822015978 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 9000 in
theorem check296 : band 296 301 :=
  chunk_sound 296 5 24712917110582472756449317247421626407624756711883242477121254719 (by decide +kernel)

theorem covered : band 2 301 :=
  (join (join (join (join (join (join check2 check8) (join check14 check20)) (join (join check26 check32) (join check38 check44))) (join (join (join check50 check56) (join check62 check68)) (join (join check74 check80) (join check86 check92)))) (join (join (join (join check98 check104) (join check110 check116)) (join (join check122 check128) (join check134 check140))) (join (join (join check146 check152) (join check158 check164)) (join (join check170 check176) (join check182 check188))))) (join (join (join (join (join check194 check200) (join check206 check212)) (join (join check218 check224) (join check230 check236))) (join (join (join check242 check248) (join check254 check260)) (join (join check266 check272) (join check278 check284)))) (join check290 check296)))

end MirrorTest

theorem OMA.solution : OMA.R_OeisA83753_conjecture_R1_H1_R1_H3_R1_H1_R2.H1 := by
  intro x j lo hi hj
  exact MirrorTest.covered x lo (Nat.lt_succ_of_le hi) j hj
