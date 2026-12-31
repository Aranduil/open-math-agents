import OMAReductions.R_oeis_a072218_R1
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

-- Reduction oeis-a072218.R1.H1.R1 of step oeis-a072218.R1.H1
-- Credit: @PythonProgrammer77
-- Source: https://oeis.org/A072218
-- Source: https://oeis.org/A072216
-- Source: https://oeis.org/A072217

namespace OMA.R_oeis_a072218_R1_H1_R1

open OMA.S_oeis_a072218

/-!
An exact characterization for each length through five. The third,
fourth and fifth records are respectively equivalent to nonconvergence
from explicit lists of 2, 5 and 74 states. No separation of the
individual orbits is assumed. We prove the implications 5 → 4 → 3.

For the four larger lengths, H1 is a bounded verification problem.
Under H1, the ninth record alone implies every record in the question.
H2, the absence of a first hit after time 98 from a nine-digit start,
is then both necessary and sufficient. The lemma nine_forces proves
necessity despite the original statement only naming the endpoint.
-/


/-- A hit at time t is stable with every budget of at least t. -/
lemma stable {f n t p : ℕ} (h : firstWithin f n = some (t,p)) :
    t ≤ f ∧ n ≤ p ∧ ∀ g : ℕ, t ≤ g → firstWithin g n = some (t,p) := by
  induction f generalizing n t with
  | zero => simp [firstWithin] at h
  | succ f ih =>
    rw [firstWithin] at h
    dsimp only at h
    split at h
    · rename_i pal
      simp only [Option.some.injEq,Prod.mk.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      refine ⟨by omega,by omega,?_⟩
      rintro (_|g) hg
      · omega
      · rw [firstWithin]
        dsimp only
        rw [if_pos pal]
    · rename_i miss
      obtain ⟨⟨u,q⟩,hu,he⟩ := Option.map_eq_some_iff.mp h
      change (u+1,q) = (t,p) at he
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      obtain ⟨small,le,all⟩ := ih hu
      refine ⟨by omega,by omega,?_⟩
      rintro (_|g) hg
      · omega
      · rw [firstWithin]
        dsimp only
        rw [if_neg miss, all g (by omega)]
        rfl

lemma no_shorter {f n : ℕ} (noneYet : firstWithin f n = none) {i : ℕ} (hi : i ≤ f) :
    firstWithin i n = none := by
  cases h : firstWithin i n with
  | none => rfl
  | some a =>
    rcases a with ⟨t,p⟩
    have e := stable h
    rw [e.2.2 f (e.1.trans hi)] at noneYet
    contradiction

lemma delay {f n t p : ℕ} (h : firstWithin f n = some (t,p)) {k : ℕ}
    (hk : firstWithin k n = none) : k < t := by
  by_contra! le
  rw [(stable h).2.2 k le] at hk
  contradiction

/-- After an initial segment with no hit we may restart at its last state. -/
lemma shift (i f n : ℕ) (h : firstWithin i n = none) :
    firstWithin (f+i) n =
      (firstWithin f ((fun x => x + reverseDecimal x)^[i] n)).map
        (fun z => (z.1+i,z.2)) := by
  induction i generalizing n with
  | zero => simp
  | succ i ih =>
    rw [firstWithin] at h
    dsimp only at h
    split at h
    · contradiction
    rename_i miss
    rw [Nat.add_succ,firstWithin]
    dsimp only
    rw [if_neg miss, ih _ (Option.map_eq_none_iff.mp h),Function.iterate_succ_apply]
    rw [Option.map_map]
    rfl

lemma restart (i n : ℕ) (h : firstWithin i n = none) :
    (∀ f, firstWithin f n = none) ↔
    (∀ f, firstWithin f ((fun x => x + reverseDecimal x)^[i] n) = none) := by
  constructor
  · intro all f
    exact Option.map_eq_none_iff.mp ((shift i f n h).symm.trans (all (f+i)))
  · intro all f
    by_cases small : f ≤ i
    · exact no_shorter h small
    have he := shift i (f-i) n h
    rw [Nat.sub_add_cancel (by omega),all] at he
    exact he

lemma endpoint_exceeded {n k p : ℕ} (noHit : firstWithin k n = none)
    (big : p < (fun x => x + reverseDecimal x)^[k] n) {t : ℕ}
    (h : firstWithin t n = some (t,p)) : False := by
  have lt := delay h noHit
  have he := shift k (t-k) n noHit
  rw [Nat.sub_add_cancel lt.le,h] at he
  obtain ⟨⟨u,q⟩,hu,hq⟩ := Option.map_eq_some_iff.mp he.symm
  change (u+k,q) = (t,p) at hq
  have e := (Prod.mk.inj hq).2
  exact (not_lt_of_ge ((stable hu).2.1.trans e.le)) big


/-- The finite test handles all ordinary competitors. An exceptional
competitor must pass the proposed endpoint before any palindrome and
enter one of the designated orbits in at most K steps. -/
lemma exact_test (d p n t K : ℕ) (A : List ℕ) (hn : hasLength d n)
    (hit : firstWithin t n = some (t,p)) (ht : t ≤ K)
    (check : ∀ m, hasLength d m →
      (match firstWithin K m with
      | some (u,_) => decide (u ≤ t ∧ (u = t → n ≤ m))
      | none => decide (p < (fun x => x + reverseDecimal x)^[K] m) &&
          (List.range 9).any (fun i => decide (i+1 ≤ K) &&
            A.contains ((fun x => x + reverseDecimal x)^[i+1] m))) = true)
    (represented : ∀ a ∈ A, ∃ m i : ℕ, hasLength d m ∧ firstWithin K m = none ∧
      i ≤ K ∧ (fun x => x + reverseDecimal x)^[i] m = a) :
    recordEndpoint d p ↔ ∀ a ∈ A, ∀ f, firstWithin f a = none := by
  constructor
  · rintro ⟨w,s,hw,hs,top⟩ a ha
    have bound : s ≤ t := by
      have test := check w hw
      cases e : firstWithin K w with
      | none =>
        rw [e] at test
        exact (endpoint_exceeded e (of_decide_eq_true (Bool.and_eq_true_iff.mp test).1) hs).elim
      | some val =>
        rcases val with ⟨u,q⟩
        rw [e] at test
        have eq := ((stable hs).2.2 (s+u) (by omega)).symm.trans
          ((stable e).2.2 (s+u) (by omega))
        have su := (Prod.mk.inj (Option.some.inj eq)).1
        exact su.le.trans (of_decide_eq_true test).1
    obtain ⟨m,i,hm,noneYet,small,rfl⟩ := represented a ha
    apply (restart i m (no_shorter noneYet small)).mp
    intro f
    cases e : firstWithin f m with
    | none => rfl
    | some val =>
      rcases val with ⟨u,q⟩
      have bad := (top m u q hm ((stable e).2.2 _ le_rfl)).1
      have large := delay e noneYet
      omega
  · intro never
    refine ⟨n,t,hn,hit,?_⟩
    intro m u q hm h
    have test := check m hm
    cases e : firstWithin K m with
    | none =>
      rw [e] at test
      obtain ⟨i,_,hi⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp test).2
      obtain ⟨small,mem⟩ := Bool.and_eq_true_iff.mp hi
      have vanish := (restart (i+1) m (no_shorter e (of_decide_eq_true small))).mpr
        (never _ (List.contains_iff_mem.mp mem))
      rw [vanish] at h
      contradiction
    | some val =>
      rcases val with ⟨v,z⟩
      rw [e] at test
      have eq := ((stable h).2.2 (u+v) (by omega)).symm.trans
        ((stable e).2.2 (u+v) (by omega))
      rw [(Prod.mk.inj (Option.some.inj eq)).1]
      exact of_decide_eq_true test



lemma batch (s a b : ℕ) {p : ℕ → Bool}
    (ha : (List.range' s a).all p = true)
    (hb : (List.range' (s+a) b).all p = true) :
    (List.range' s (a+b)).all p = true := by
  apply List.all_eq_true.mpr
  intro m hm
  obtain ⟨j,hj,rfl⟩ := List.mem_range'.mp hm
  by_cases less : j < a
  · exact List.all_eq_true.mp ha _ (List.mem_range'.mpr ⟨j,less,rfl⟩)
  · exact List.all_eq_true.mp hb _ (List.mem_range'.mpr ⟨j-a,by omega,by omega⟩)

lemma via_table (d p n t K : ℕ) (A : List ℕ) (hn : hasLength d n)
    (hit : firstWithin t n = some (t,p)) (ht : t ≤ K)
    (check : (List.range' (10^(d-1)) (10^d - 10^(d-1))).all (fun m =>
      match firstWithin K m with
      | some (u,_) => decide (u ≤ t ∧ (u = t → n ≤ m))
      | none => decide (p < (fun x => x + reverseDecimal x)^[K] m) &&
          (List.range 9).any (fun i => decide (i+1 ≤ K) &&
            A.contains ((fun x => x + reverseDecimal x)^[i+1] m))) = true)
    (W : List (ℕ × ℕ))
    (cover : W.map (fun z => (fun x => x + reverseDecimal x)^[z.2] z.1) = A)
    (attained : W.all (fun z => decide (10^(d-1) ≤ z.1 ∧ z.1 < 10^d ∧
      firstWithin K z.1 = none ∧ z.2 ≤ K)) = true) :
    recordEndpoint d p ↔ ∀ a ∈ A, ∀ f, firstWithin f a = none := by
  apply exact_test d p n t K A hn hit ht
  · intro m hm
    unfold hasLength at hm
    exact List.all_eq_true.mp check m (List.mem_range'.mpr ⟨m-10^(d-1),by omega,by omega⟩)
  · intro a ha
    rw [← cover] at ha
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
    obtain ⟨lo,hi,h,small⟩ := of_decide_eq_true (List.all_eq_true.mp attained _ hz)
    exact ⟨z.1,z.2,⟨lo,hi⟩,h,small,rfl⟩


lemma reverse_five (a b c d e : ℕ)
    (ha : 0 < a) (ha' : a ≤ 9) (hb : b ≤ 9) (hc : c ≤ 9) (hd : d ≤ 9) (he : e ≤ 9) :
    reverseDecimal (10000*a+1000*b+100*c+10*d+e) = 10000*e+1000*d+100*c+10*b+a := by
  have append (x y : ℕ) (hx : 0 < x) (hy : y ≤ 9) :
      Nat.digits 10 (10*x+y) = y :: Nat.digits 10 x := by
    rw [Nat.digits_def' (by decide) (by omega)]
    rw [show (10*x+y)%10=y by omega, show (10*x+y)/10=x by omega]
  unfold reverseDecimal
  rw [show 10000*a+1000*b+100*c+10*d+e = 10*(10*(10*(10*a+b)+c)+d)+e by omega,
    append _ _ (by omega) he,append _ _ (by omega) hd,append _ _ (by omega) hc,
    append _ _ ha hb,Nat.digits_of_lt 10 a (by omega) (by omega)]
  simp only [List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append,
    Nat.ofDigits_cons,Nat.ofDigits_nil]
  ring

/-- Move the outer and inner paired sums as far to the right as possible.
Only 18 · 19 · 10 representative starts are needed at length five. -/
lemma canonical_five (m : ℕ) (hm : hasLength 5 m) :
    let rep (x y z : ℕ) := 10000 * max 1 (x-9) + 1000*(y-9) + 100*z +
      10*(y-(y-9)) + (x-max 1 (x-9))
    ∃ x ∈ List.range' 1 18, ∃ y ∈ List.range 19, ∃ z ∈ List.range 10,
      rep x y z ≤ m ∧ rep x y z + reverseDecimal (rep x y z) = m + reverseDecimal m := by
  intro rep
  change 10000 ≤ m ∧ m < 100000 at hm
  let a := m / 10000
  let b := m / 1000 % 10
  let c := m / 100 % 10
  let d := m / 10 % 10
  let e := m % 10
  have ha : 0 < a := by unfold a; omega
  have ha' : a ≤ 9 := by unfold a; omega
  have hb : b ≤ 9 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  have hc : c ≤ 9 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  have hd : d ≤ 9 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  have he : e ≤ 9 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  have eq : m = 10000*a+1000*b+100*c+10*d+e := by
    have h0 := Nat.mod_add_div m 10
    have h1 := Nat.mod_add_div (m/10) 10
    have h2 := Nat.mod_add_div (m/100) 10
    have h3 := Nat.mod_add_div (m/1000) 10
    norm_num only [Nat.div_div_eq_div_mul,Nat.reduceMul] at h1 h2 h3
    unfold a b c d e
    omega
  refine ⟨a+e,List.mem_range'.mpr ⟨a+e-1,by omega,by omega⟩,
    b+d,List.mem_range.mpr (by omega),c,List.mem_range.mpr (by omega),?_⟩
  rw [eq]
  dsimp only [rep]
  rw [reverse_five _ _ _ _ _ ha ha' hb hc hd he,
      reverse_five _ _ _ _ _ (by omega) (by omega) (by omega) hc (by omega) (by omega)]
  constructor <;> omega



lemma same_sum (x y : ℕ) (h : x + reverseDecimal x = y + reverseDecimal y) (k : ℕ) :
    firstWithin (k+1) x = firstWithin (k+1) y ∧
    (fun a => a + reverseDecimal a)^[k+1] x = (fun a => a + reverseDecimal a)^[k+1] y := by
  constructor
  · rw [firstWithin,firstWithin,h]
  · rw [Function.iterate_succ_apply,Function.iterate_succ_apply]
    exact congrArg _ h

lemma transfer (n t p k : ℕ) (A : List ℕ) (x y : ℕ)
    (small : x ≤ y) (h : x + reverseDecimal x = y + reverseDecimal y) :
    let test (m : ℕ) := match firstWithin (k+1) m with
      | some (u,_) => decide (u ≤ t ∧ (u = t → n ≤ m))
      | none => decide (p < (fun z => z + reverseDecimal z)^[k+1] m) &&
          (List.range 9).any (fun i => decide (i+1 ≤ k+1) &&
            A.contains ((fun z => z + reverseDecimal z)^[i+1] m))
    test x = true → test y = true := by
  intro test good
  unfold test at *
  rw [← (same_sum x y h k).1,← (same_sum x y h k).2]
  cases e : firstWithin (k+1) x with
  | none =>
    rw [e] at good
    have eq (i : ℕ) := (same_sum x y h i).2
    simp only [← eq]
    exact good
  | some r =>
    rcases r with ⟨u,q⟩
    rw [e] at good
    obtain ⟨hu,tie⟩ := of_decide_eq_true good
    exact decide_eq_true ⟨hu,fun he => le_trans (tie he) small⟩


set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
lemma record_1 : recordEndpoint 1 11 ↔
    ∀ a ∈ ([] : List ℕ), ∀ f, firstWithin f a = none := by
  refine via_table 1 11 5 2 4 _ (by unfold hasLength; decide)
    (by decide +kernel) (by decide) ?_ [] (by decide +kernel) (by decide +kernel)
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
lemma record_2 : recordEndpoint 2 8813200023188 ↔
    ∀ a ∈ ([] : List ℕ), ∀ f, firstWithin f a = none := by
  refine via_table 2 8813200023188 89 24 32 _ (by unfold hasLength; decide)
    (by decide +kernel) (by decide) ?_ [] (by decide +kernel) (by decide +kernel)
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
lemma record_3 : recordEndpoint 3 8813200023188 ↔
    ∀ a ∈ ([52514, 96558] : List ℕ), ∀ f, firstWithin f a = none := by
  refine via_table 3 8813200023188 187 23 32 _ (by unfold hasLength; decide)
    (by decide +kernel) (by decide) ?_ [(196, 5), (879, 4)] (by decide +kernel) (by decide +kernel)
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
lemma record_4 : recordEndpoint 4 8813200023188 ↔
    ∀ a ∈ ([52514, 96558, 97768, 83127, 19998] : List ℕ), ∀ f, firstWithin f a = none := by
  refine via_table 4 8813200023188 1297 21 32 _ (by unfold hasLength; decide)
    (by decide +kernel) (by decide) ?_ [(1495, 3), (1497, 3), (1997, 3), (7059, 2), (9999, 1)] (by decide +kernel) (by decide +kernel)
  refine batch _ 4500 4500 ?_ ?_
  · refine batch _ 2000 2500 ?_ ?_
    · refine batch _ 1000 1000 ?_ ?_
      · refine batch _ 500 500 ?_ ?_
        · as_aux_lemma => decide +kernel
        · as_aux_lemma => decide +kernel
      · refine batch _ 500 500 ?_ ?_
        · as_aux_lemma => decide +kernel
        · as_aux_lemma => decide +kernel
    · refine batch _ 1000 1500 ?_ ?_
      · refine batch _ 500 500 ?_ ?_
        · as_aux_lemma => decide +kernel
        · as_aux_lemma => decide +kernel
      · refine batch _ 500 1000 ?_ ?_
        · as_aux_lemma => decide +kernel
        · refine batch _ 500 500 ?_ ?_
          · as_aux_lemma => decide +kernel
          · as_aux_lemma => decide +kernel
  · refine batch _ 2000 2500 ?_ ?_
    · refine batch _ 1000 1000 ?_ ?_
      · refine batch _ 500 500 ?_ ?_
        · as_aux_lemma => decide +kernel
        · as_aux_lemma => decide +kernel
      · refine batch _ 500 500 ?_ ?_
        · as_aux_lemma => decide +kernel
        · as_aux_lemma => decide +kernel
    · refine batch _ 1000 1500 ?_ ?_
      · refine batch _ 500 500 ?_ ?_
        · as_aux_lemma => decide +kernel
        · as_aux_lemma => decide +kernel
      · refine batch _ 500 1000 ?_ ?_
        · as_aux_lemma => decide +kernel
        · refine batch _ 500 500 ?_ ?_
          · as_aux_lemma => decide +kernel
          · as_aux_lemma => decide +kernel

lemma pieces {α : Type} {L : List α} {P : α → Bool} (i : ℕ)
    (a : (L.take i).all P = true) (b : (L.drop i).all P = true) : L.all P = true := by
  calc
    L.all P = (L.take i ++ L.drop i).all P := congrArg (List.all · P) (List.take_append_drop i L).symm
    _ = true := by rw [List.all_append,a,b]; rfl


set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
lemma record_5 : recordEndpoint 5 4668731596684224866951378664 ↔
    ∀ a ∈ ([10755470, 904508, 948948, 836737, 9533348, 6123205, 1072269, 903408, 947848, 1038939, 179507,
      372163, 1054449, 19589581, 1196811, 189908, 945538, 427713, 867757, 1087779, 840037, 953348,
      9092908, 382173, 186571, 844437, 952248, 426613, 914518, 102719, 9288928, 9374838, 930028,
      4692864, 1007809, 728926, 182353171, 970068, 179307, 1079980, 1084380, 2089791, 10082710,
      425513, 7199016, 9399038, 395483, 417703, 506704, 9497048, 617815, 628925, 158594, 753346,
      757746, 4717064, 752246, 854447, 7088906, 824417, 924528, 9484948, 946748, 951148, 9068708,
      9313128, 922218, 977768, 950048, 188197, 189797, 1074469, 1068969, 199998] : List ℕ), ∀ f, firstWithin f a = none := by
  let A := ([10755470, 904508, 948948, 836737, 9533348, 6123205, 1072269, 903408, 947848, 1038939, 179507,
      372163, 1054449, 19589581, 1196811, 189908, 945538, 427713, 867757, 1087779, 840037, 953348,
      9092908, 382173, 186571, 844437, 952248, 426613, 914518, 102719, 9288928, 9374838, 930028,
      4692864, 1007809, 728926, 182353171, 970068, 179307, 1079980, 1084380, 2089791, 10082710,
      425513, 7199016, 9399038, 395483, 417703, 506704, 9497048, 617815, 628925, 158594, 753346,
      757746, 4717064, 752246, 854447, 7088906, 824417, 924528, 9484948, 946748, 951148, 9068708,
      9313128, 922218, 977768, 950048, 188197, 189797, 1074469, 1068969, 199998] : List ℕ)
  let W := ([(10538, 4), (10553, 4), (10563, 4), (10577, 3), (10583, 6), (10585, 6), (10638, 3), (10653, 4),
      (10663, 4), (10668, 3), (10697, 2), (10715, 3), (10728, 3), (10735, 8), (10746, 5), (10748,
      2), (10783, 4), (10785, 3), (10787, 3), (10788, 3), (10877, 3), (10883, 4), (10963, 6),
      (10965, 3), (10969, 2), (10977, 3), (10983, 4), (10985, 3), (12797, 3), (12898, 1), (13097,
      5), (13197, 5), (13397, 3), (13596, 5), (13694, 5), (14096, 3), (14698, 8), (15297, 3),
      (15597, 2), (18598, 2), (18798, 2), (19098, 3), (20459, 5), (30389, 2), (30399, 6), (30929,
      6), (30959, 2), (30979, 2), (40069, 2), (40429, 5), (50569, 2), (50579, 2), (59299, 1),
      (60289, 2), (60489, 2), (60659, 4), (60689, 2), (70379, 2), (70559, 4), (70949, 2), (80049,
      2), (80059, 4), (80069, 2), (80269, 2), (80279, 4), (80289, 4), (80439, 2), (80489, 2),
      (80669, 2), (89099, 1), (89899, 1), (90379, 2), (90579, 2), (99999, 1)] : List (ℕ × ℕ))
  refine exact_test 5 4668731596684224866951378664 10911 55 80 A (by unfold hasLength; decide)
    (by decide +kernel) (by decide) ?_ ?_
  · let rep (x y z : ℕ) := 10000 * max 1 (x-9) + 1000*(y-9) + 100*z +
      10*(y-(y-9)) + (x-max 1 (x-9))
    let test (m : ℕ) := match firstWithin 80 m with
      | some (u,_) => decide (u ≤ 55 ∧ (u = 55 → 10911 ≤ m))
      | none => decide (4668731596684224866951378664 < (fun z => z + reverseDecimal z)^[80] m) &&
          (List.range 9).any (fun i => decide (i+1 ≤ 80) &&
            A.contains ((fun z => z + reverseDecimal z)^[i+1] m))
    have checked : (List.range' 1 18).all (fun x =>
        (List.range 19).all (fun y => (List.range 10).all (fun z => test (rep x y z)))) = true := by
      dsimp only [A,test,rep]
      refine batch _ 9 9 ?_ ?_
      · refine batch _ 4 5 ?_ ?_
        · refine batch _ 2 2 ?_ ?_
          · refine batch _ 1 1 ?_ ?_
            · as_aux_lemma => decide +kernel
            · as_aux_lemma => decide +kernel
          · refine batch _ 1 1 ?_ ?_
            · as_aux_lemma => decide +kernel
            · as_aux_lemma => decide +kernel
        · refine batch _ 2 3 ?_ ?_
          · refine batch _ 1 1 ?_ ?_
            · as_aux_lemma => decide +kernel
            · as_aux_lemma => decide +kernel
          · refine batch _ 1 2 ?_ ?_
            · as_aux_lemma => decide +kernel
            · refine batch _ 1 1 ?_ ?_
              · as_aux_lemma => decide +kernel
              · as_aux_lemma => decide +kernel
      · refine batch _ 4 5 ?_ ?_
        · refine batch _ 2 2 ?_ ?_
          · refine batch _ 1 1 ?_ ?_
            · as_aux_lemma => decide +kernel
            · as_aux_lemma => decide +kernel
          · refine batch _ 1 1 ?_ ?_
            · as_aux_lemma => decide +kernel
            · as_aux_lemma => decide +kernel
        · refine batch _ 2 3 ?_ ?_
          · refine batch _ 1 1 ?_ ?_
            · as_aux_lemma => decide +kernel
            · as_aux_lemma => decide +kernel
          · refine batch _ 1 2 ?_ ?_
            · as_aux_lemma => decide +kernel
            · refine batch _ 1 1 ?_ ?_
              · as_aux_lemma => decide +kernel
              · as_aux_lemma => decide +kernel
    intro m hm
    obtain ⟨x,hx,y,hy,z,hz,le,eq⟩ := canonical_five m hm
    apply transfer 10911 55 4668731596684224866951378664 79 A (rep x y z) m le eq
    exact List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp checked _ hx) _ hy) _ hz
  · have cover : W.map (fun z => (fun x => x + reverseDecimal x)^[z.2] z.1) = A := by
      dsimp only [W,A]
      decide +kernel
    have att : W.all (fun z => decide (10000 ≤ z.1 ∧ z.1 < 100000 ∧
        firstWithin 80 z.1 = none ∧ z.2 ≤ 80)) = true := by
      dsimp only [W]
      apply pieces 40
      all_goals apply pieces 20
      all_goals apply pieces 10
      all_goals apply pieces 5
      all_goals as_aux_lemma => decide +kernel
    intro a ha
    rw [← cover] at ha
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
    obtain ⟨lo,hi,h,small⟩ := of_decide_eq_true (List.all_eq_true.mp att _ hz)
    exact ⟨z.1,z.2,⟨lo,hi⟩,h,small,rfl⟩

/-- All tests here have a finite bound, including the 160-addition limit.
In the second branch the path reaches nine digits with at least 98
additional steps available, and goes beyond the proposed endpoint. -/
def H1 : Prop :=
  ∀ d n t p : ℕ, (d,n,t,p) ∈ ([
    (6,150296,64,682049569465550121055564965940286),
    (7,9008299,96,555458774083726674580862268085476627380477854555),
    (8,15002893,96,555458774083726674580862268085476627380477854555),
    (9,140669390,98,1345428953367763125675365555635765213677633598245431)]
    : List (ℕ × ℕ × ℕ × ℕ)) → ∀ m, hasLength d m →
    match firstWithin 160 m with
    | some (u,_) => u ≤ t ∧ (u = t → n ≤ m)
    | none => p < (fun x => x + reverseDecimal x)^[160] m ∧
        ∃ i : ℕ, i ≤ 62 ∧ hasLength 9 ((fun x => x + reverseDecimal x)^[i] m)

/-- The sole unbounded test, concerning only nine-digit starts. -/
def H2 : Prop :=
  ∀ m, hasLength 9 m → firstWithin 98 m = none → ∀ f, firstWithin f m = none

lemma pass_to_nine (h : H2) (n i : ℕ)
    (nine : hasLength 9 ((fun x => x + reverseDecimal x)^[i] n))
    (stop : firstWithin (98+i) n = none) :
    ∀ f, firstWithin f n = none := by
  have empty := no_shorter stop (show i ≤ 98+i by omega)
  apply (restart i n empty).mpr
  apply h _ nine
  exact Option.map_eq_none_iff.mp ((shift i 98 n empty).symm.trans stop)

lemma longer (checks : H1) (never : H2) (d n t p : ℕ)
    (row : (d,n,t,p) ∈ ([
    (6,150296,64,682049569465550121055564965940286),
    (7,9008299,96,555458774083726674580862268085476627380477854555),
    (8,15002893,96,555458774083726674580862268085476627380477854555),
    (9,140669390,98,1345428953367763125675365555635765213677633598245431)]
    : List (ℕ × ℕ × ℕ × ℕ)))
    (hn : hasLength d n) (hit : firstWithin t n = some (t,p)) : recordEndpoint d p := by
  refine ⟨n,t,hn,hit,?_⟩
  intro m u q hm hu
  have test := checks d n t p row m hm
  cases he : firstWithin 160 m with
  | some r =>
    rcases r with ⟨v,z⟩
    rw [he] at test
    have eq := ((stable hu).2.2 (u+v) (by omega)).symm.trans
      ((stable he).2.2 (u+v) (by omega))
    rw [(Prod.mk.inj (Option.some.inj eq)).1]
    exact test
  | none =>
    rw [he] at test
    obtain ⟨_,i,le,nine⟩ := test
    rw [pass_to_nine never m i nine (no_shorter he (by omega))] at hu
    contradiction

/-- Under the finite tests, the ninth endpoint itself forces H2.
The numerical value of the endpoint matters here, since the statement
does not specify a winning delay. -/
lemma nine_forces (checks : H1)
    (winning : recordEndpoint 9 1345428953367763125675365555635765213677633598245431) :
    H2 := by
  obtain ⟨n,t,hn,hit,top⟩ := winning
  have test := checks 9 140669390 98 1345428953367763125675365555635765213677633598245431
    (by decide) n hn
  have small : t ≤ 98 := by
    cases he : firstWithin 160 n with
    | none =>
      rw [he] at test
      exact (endpoint_exceeded he test.1 hit).elim
    | some r =>
      rcases r with ⟨v,z⟩
      rw [he] at test
      have eq := ((stable hit).2.2 (t+v) (by omega)).symm.trans
        ((stable he).2.2 (t+v) (by omega))
      rw [(Prod.mk.inj (Option.some.inj eq)).1]
      exact test.1
  intro m hm late f
  cases he : firstWithin f m with
  | none => rfl
  | some r =>
    rcases r with ⟨v,z⟩
    have gt := delay he late
    have le := (top m v z hm ((stable he).2.2 _ le_rfl)).1
    omega

lemma four_to_three (four : recordEndpoint 4 8813200023188) :
    recordEndpoint 3 8813200023188 := by
  apply record_3.mpr
  intro a ha
  apply record_4.mp four a
  simp at ha
  rcases ha with rfl|rfl <;> decide

lemma five_to_four (five : recordEndpoint 5 4668731596684224866951378664) :
    recordEndpoint 4 8813200023188 := by
  apply record_4.mpr
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl
  · exact (restart 4 52514 (by decide +kernel)).mpr (record_5.mp five _ (by decide +kernel))
  · exact (restart 2 96558 (by decide +kernel)).mpr (record_5.mp five _ (by decide +kernel))
  · exact (restart 2 97768 (by decide +kernel)).mpr (record_5.mp five _ (by decide +kernel))
  · exact (restart 4 83127 (by decide +kernel)).mpr (record_5.mp five _ (by decide +kernel))
  · exact (restart 3 19998 (by decide +kernel)).mpr (record_5.mp five _ (by decide +kernel))

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
lemma five_from_nine (never : H2) : recordEndpoint 5 4668731596684224866951378664 := by
  let A := ([10755470, 904508, 948948, 836737, 9533348, 6123205, 1072269, 903408, 947848, 1038939, 179507,
      372163, 1054449, 19589581, 1196811, 189908, 945538, 427713, 867757, 1087779, 840037, 953348,
      9092908, 382173, 186571, 844437, 952248, 426613, 914518, 102719, 9288928, 9374838, 930028,
      4692864, 1007809, 728926, 182353171, 970068, 179307, 1079980, 1084380, 2089791, 10082710,
      425513, 7199016, 9399038, 395483, 417703, 506704, 9497048, 617815, 628925, 158594, 753346,
      757746, 4717064, 752246, 854447, 7088906, 824417, 924528, 9484948, 946748, 951148, 9068708,
      9313128, 922218, 977768, 950048, 188197, 189797, 1074469, 1068969, 199998] : List ℕ)
  have checked : A.all (fun n => decide (firstWithin 123 n = none) &&
      (List.range 26).any (fun i =>
        let x := (fun z => z + reverseDecimal z)^[i] n
        decide (100000000 ≤ x ∧ x < 1000000000))) = true := by
    dsimp only [A]
    apply pieces 40
    all_goals apply pieces 20
    all_goals apply pieces 10
    all_goals apply pieces 5
    all_goals as_aux_lemma => decide +kernel
  apply record_5.mpr
  intro a ha
  obtain ⟨t,u⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked a ha)
  obtain ⟨i,hi,mem⟩ := List.any_eq_true.mp u
  have lt := List.mem_range.mp hi
  have nine := of_decide_eq_true mem
  apply pass_to_nine never a i nine
  exact no_shorter (of_decide_eq_true t) (by omega)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
theorem main : H1 → H2 → OMA.R_oeis_a072218_R1.H1 := by
  intro checks never i _
  have five := five_from_nine never
  have four := five_to_four five
  rcases i with ⟨i,hi⟩
  change i < 9 at hi
  interval_cases i
  · exact record_1.mpr (by simp)
  · exact record_2.mpr (by simp)
  · exact four_to_three four
  · exact four
  · exact five
  · exact longer checks never 6 150296 64 682049569465550121055564965940286
      (by decide) (by unfold hasLength; decide) (by decide +kernel)
  · exact longer checks never 7 9008299 96 555458774083726674580862268085476627380477854555
      (by decide) (by unfold hasLength; decide) (by decide +kernel)
  · exact longer checks never 8 15002893 96 555458774083726674580862268085476627380477854555
      (by decide) (by unfold hasLength; decide) (by decide +kernel)
  · exact longer checks never 9 140669390 98 1345428953367763125675365555635765213677633598245431
      (by decide) (by unfold hasLength; decide) (by decide +kernel)

end OMA.R_oeis_a072218_R1_H1_R1
