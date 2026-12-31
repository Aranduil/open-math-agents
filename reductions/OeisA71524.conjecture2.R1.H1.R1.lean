import OMAReductions.R_OeisA71524_conjecture2_R1
import Mathlib

/-!
# Sun's prime indicators, even orders (OEIS A071524)

For exponent one, arbitrarily large nonsingular orders follow from long
prime gaps. A first nonzero discrepancy after a singular extension
produces a larger nonsingular Hankel section. This is the finite
recurrence argument behind Kronecker's Hankel criterion.
-/
-- Reduction OeisA71524.conjecture2.R1.H1.R1 of step OeisA71524.conjecture2.R1.H1
-- Credit: @kumagi

namespace OMA.R_OeisA71524_conjecture2_R1_H1_R1

open Finset Matrix

lemma lastIndex {F : ℕ → ℕ → ℤ} {k n : ℕ} (hkn : k ≤ n)
    (hk : Matrix.det (fun i j : Fin k => F i.val j.val) ≠ 0)
    (v : Fin n → ℤ) (hv : v ≠ 0)
    (hz : ∀ i : ℕ, i < n → ∑ j : Fin n, F i j.val * v j = 0) :
    ∃ j : Fin n, k ≤ j.val ∧ v j ≠ 0 ∧ ∀ l : Fin n, j.val < l.val → v l = 0 := by
  let S := univ.filter (fun j => v j ≠ 0)
  have hs : S.Nonempty := by
    by_contra h
    exact hv (funext fun j => by
      change v j = 0
      by_contra hj
      exact h ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩)
  let j := S.max' hs
  have hj := (mem_filter.mp (show j ∈ S from S.max'_mem hs)).2
  have htail (l : Fin n) (h : j.val < l.val) : v l = 0 := by
    by_contra hh
    exact (not_le.mpr (show j < l from h)) (S.le_max' l (mem_filter.mpr ⟨mem_univ _,hh⟩))
  refine ⟨j,?_,hj,htail⟩
  by_contra! h
  let e : Fin k → Fin n := Fin.castLE hkn
  apply hk
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨v ∘ e,fun he => hj (congrFun he ⟨j.val,h⟩),funext fun i => ?_⟩
  change ∑ l : Fin k, F i.val l.val * v (e l) = 0
  rw [← hz i.val (lt_of_lt_of_le i.isLt hkn)]
  refine Fintype.sum_of_injective e (fun a b hab => Fin.ext (congrArg (@Fin.val n) hab)) _ _ ?_ (fun _ => rfl)
  intro l hl
  have hl' : k ≤ l.val := le_of_not_gt fun h' => hl ⟨⟨l.val,h'⟩,rfl⟩
  rw [htail l (lt_of_lt_of_le h hl'),mul_zero]

/-- A discrepancy at t with all previous discrepancies zero implies
nonsingularity at order t+1, provided the initial order k is good. -/
lemma jump {a : ℕ → ℤ} {k t : ℕ} (hkt : k ≤ t)
    (hk : Matrix.det (fun i j : Fin k => a (i.val+j.val)) ≠ 0)
    (w : Fin (k+1) → ℤ)
    (hpre : ∀ i : ℕ, i < t → ∑ s : Fin (k+1), a (i+s.val) * w s = 0)
    (ht : ∑ s : Fin (k+1), a (t+s.val) * w s ≠ 0) :
    Matrix.det (fun i j : Fin (t+1) => a (i.val+j.val)) ≠ 0 := by
  intro h
  obtain ⟨v,hv,hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  have rows (i : ℕ) (hi : i < t+1) : ∑ j : Fin (t+1), a (i+j.val) * v j = 0 :=
    congrFun hz ⟨i,hi⟩
  obtain ⟨j,hj,hvj,tail⟩ := lastIndex (F := fun i j => a (i+j)) (by omega) hk v hv rows
  have hh : ∑ l : Fin (t+1), (∑ s : Fin (k+1), a (t-j.val+l.val+s.val) * w s) * v l = 0 := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro s _
    rw [← zero_mul (w s),← rows (t-j.val+s.val) (by omega),Finset.sum_mul]
    apply sum_congr rfl
    intro l _
    rw [show t-j.val+l.val+s.val = t-j.val+s.val+l.val by omega,mul_right_comm]
  rw [sum_eq_single j] at hh
  · rw [Nat.sub_add_cancel (by omega)] at hh
    exact mul_ne_zero ht hvj hh
  · intro l _ hne
    rcases lt_or_gt_of_ne hne with hl|hl
    · rw [hpre _ (by omega),zero_mul]
    · rw [tail l hl,mul_zero]
  · simp


/-- The exponent-one Hankel matrices have unbounded good orders. -/
def H1 : Prop := ∀ B : ℕ, ∃ k : ℕ, B ≤ k ∧
  Matrix.det (fun i j : Fin k => if (2*(i.val+j.val)+3).Prime then (1:ℤ) else 0) ≠ 0

/-- Cofinal perfect matching sign imbalance for the higher powers. -/
def H2 : Prop := ∀ m : ℕ, 0 < m → ∀ B : ℕ, ∃ k : ℕ, B ≤ k ∧
  (∑ σ : Equiv.Perm (Fin k),
    if ∀ j : Fin k, ((2*(σ j).val+1)^(2^m)+(2*j.val+2)^(2^m)).Prime
    then (Equiv.Perm.sign σ : ℤ) else 0) ≠ 0

/-- Eventually, no weighting using the newest column can vanish on
all earlier rows and still vanish at the new row. -/
def H3 : Prop := ∀ m : ℕ, ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
  ∀ w : Fin (k+1) → ℤ, w (Fin.last k) ≠ 0 →
    (∀ i : ℕ, i < k →
      (∑ j : Fin (k+1), if ((2*i+1)^(2^m)+(2*j.val+2)^(2^m)).Prime then w j else 0) = 0) →
    (∑ j : Fin (k+1), if ((2*k+1)^(2^m)+(2*j.val+2)^(2^m)).Prime then w j else 0) ≠ 0

lemma isolated (k : ℕ) :
    ∃ r : ℕ, (2*(r+k)+3).Prime ∧ ∀ i : ℕ, i < k → ¬ (2*(r+i)+3).Prime := by
  let b := Nat.factorial (2*k+3)
  have hb : 0 < b := Nat.factorial_pos _
  have gap (i : ℕ) (hi : i < k) : ¬ (2*(b+i)+3).Prime := by
    have hd : 2*i+3 ∣ b := Nat.dvd_factorial (by omega) (by omega)
    apply Nat.not_prime_of_dvd_of_lt (m := 2*i+3) _ (by omega) (by omega)
    rw [show 2*(b+i)+3 = 2*b+(2*i+3) by omega]
    exact dvd_add (dvd_mul_of_dvd_right hd _) (dvd_refl _)
  have hex : ∃ n : ℕ, b ≤ n ∧ (2*n+3).Prime := by
    obtain ⟨p,hp,hprime⟩ := Nat.exists_infinite_primes (2*b+3)
    obtain ⟨l,hl⟩ := hprime.odd_of_ne_two (by omega)
    exact ⟨l-1,by omega,by rwa [show 2*(l-1)+3 = p by omega]⟩
  let n := Nat.find hex
  obtain ⟨hn,hp⟩ := Nat.find_spec hex
  change b ≤ n at hn
  change (2*n+3).Prime at hp
  have hnk : b+k ≤ n := by
    by_contra! h
    exact gap (n-b) (by omega) (by rwa [show b+(n-b) = n by omega])
  refine ⟨n-k,by rwa [Nat.sub_add_cancel (by omega)],?_⟩
  intro i hi hpi
  exact Nat.find_min hex (show n-k+i < n by omega) ⟨by omega,hpi⟩

/-- The same discrepancy also controls the intervening orders. Pad
the relation with zeros while all the available rows still annihilate it. -/
lemma beforeJump {a : ℕ → ℤ} {k t n : ℕ} (hkn : k < n) (hnt : n ≤ t)
    (w : Fin (k+1) → ℤ) (hw : w (Fin.last k) ≠ 0)
    (hpre : ∀ i : ℕ, i < t → ∑ s : Fin (k+1), a (i+s.val) * w s = 0) :
    Matrix.det (fun i j : Fin n => a (i.val+j.val)) = 0 := by
  let e : Fin (k+1) → Fin n := Fin.castLE hkn
  let v : Fin n → ℤ := fun j => if h : j.val < k+1 then w ⟨j.val,h⟩ else 0
  have hv (s : Fin (k+1)) : v (e s) = w s := by
    unfold v
    rw [dif_pos (show (e s).val < k+1 from s.isLt)]
    rfl
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨v,fun h => hw ((hv _).symm.trans (congrFun h _)), funext fun i => ?_⟩
  change ∑ j : Fin n, a (i.val+j.val) * v j = 0
  rw [← hpre i.val (lt_of_lt_of_le i.isLt hnt)]
  symm
  refine Fintype.sum_of_injective e (fun b c h => Fin.ext (congrArg (@Fin.val n) h)) _ _ ?_ ?_
  · intro j hj
    have hn : ¬ j.val < k+1 := fun h => hj ⟨⟨j.val,h⟩,rfl⟩
    simp only [v,dif_neg hn,mul_zero]
  · intro j
    rw [hv]
    rfl

/-- Existence of the next good order, with an explicit first-discrepancy
certificate whenever a gap occurs. -/
lemma extendHankel (a : ℕ → ℤ)
    (iso : ∀ k : ℕ, ∃ r : ℕ, a (r+k) = 1 ∧ ∀ i : ℕ, i < k → a (r+i) = 0)
    (k : ℕ) (hk : Matrix.det (fun i j : Fin k => a (i.val+j.val)) ≠ 0) :
    ∃ n : ℕ, k < n ∧ Matrix.det (fun i j : Fin n => a (i.val+j.val)) ≠ 0 ∧
      (∀ d : ℕ, k < d → d < n → Matrix.det (fun i j : Fin d => a (i.val+j.val)) = 0) ∧
      (n = k+1 ∨ ∃ w : Fin (k+1) → ℤ, w (Fin.last k) ≠ 0 ∧
        (∀ i : ℕ, i < n-1 → ∑ j : Fin (k+1), a (i+j.val) * w j = 0) ∧
        (∑ j : Fin (k+1), a (n-1+j.val) * w j) ≠ 0) := by
  by_cases h : Matrix.det (fun i j : Fin (k+1) => a (i.val+j.val)) = 0
  · obtain ⟨w,hw,hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
    have rows (i : ℕ) (hi : i < k+1) : ∑ j : Fin (k+1), a (i+j.val) * w j = 0 :=
      congrFun hz ⟨i,hi⟩
    obtain ⟨j,hj,hwj,_⟩ := lastIndex (F := fun i j => a (i+j)) (by omega) hk w hw rows
    have hwlast : w (Fin.last k) ≠ 0 := by
      rwa [show Fin.last k = j by ext; simp; omega]
    have hex : ∃ t : ℕ, (∑ s : Fin (k+1), a (t+s.val) * w s) ≠ 0 := by
      obtain ⟨r,hr,hgap⟩ := iso k
      refine ⟨r,?_⟩
      rw [sum_eq_single (Fin.last k)]
      · simpa only [Fin.val_last,hr,one_mul] using hwlast
      · intro l _ hl
        have hl' : l.val ≠ k := fun he => hl (Fin.ext he)
        rw [hgap _ (by omega),zero_mul]
      · simp
    have hkt : k ≤ Nat.find hex := by
      by_contra! hlt
      exact Nat.find_spec hex (rows _ (by omega))
    have hp : ∀ i : ℕ, i < Nat.find hex → ∑ j : Fin (k+1), a (i+j.val) * w j = 0 :=
      fun i hi => not_not.mp (Nat.find_min hex hi)
    exact ⟨Nat.find hex+1,by omega,jump hkt hk w hp (Nat.find_spec hex),
      fun d hd hd' => beforeJump hd (show d ≤ Nat.find hex by omega) w hwlast hp,
      Or.inr ⟨w,hwlast,hp,Nat.find_spec hex⟩⟩
  · exact ⟨k+1,by omega,h,by intros; omega,Or.inl rfl⟩

theorem cofinal : H1 := by
  intro B
  let a : ℕ → ℤ := fun i => if (2*i+3).Prime then 1 else 0
  have iso : ∀ k : ℕ, ∃ r : ℕ, a (r+k) = 1 ∧ ∀ i : ℕ, i < k → a (r+i) = 0 := by
    intro k
    obtain ⟨r,hr,hpre⟩ := isolated k
    exact ⟨r,if_pos hr,fun i hi => if_neg (hpre i hi)⟩
  induction B with
  | zero => exact ⟨0,le_rfl,by erw [Matrix.det_fin_zero]; exact one_ne_zero⟩
  | succ B ih =>
    obtain ⟨k,hk,h⟩ := ih
    obtain ⟨n,hn,hd,_⟩ := extendHankel a iso k h
    exact ⟨n,by omega,hd⟩

lemma signedCount (m k : ℕ) :
    Matrix.det (fun i j : Fin k =>
      if ((2*i.val+1)^(2^m)+(2*j.val+2)^(2^m)).Prime then (1:ℤ) else 0) =
    ∑ σ : Equiv.Perm (Fin k),
      if ∀ j : Fin k, ((2*(σ j).val+1)^(2^m)+(2*j.val+2)^(2^m)).Prime
      then (Equiv.Perm.sign σ : ℤ) else 0 := by
  erw [Matrix.det_apply']
  apply sum_congr rfl
  intro σ _
  simp only [Fintype.prod_ite_zero,prod_const_one,Int.cast_id,mul_ite,mul_one,mul_zero]

lemma weighted (m k i : ℕ) (w : Fin (k+1) → ℤ) :
    (∑ j : Fin (k+1), if ((2*i+1)^(2^m)+(2*j.val+2)^(2^m)).Prime then w j else 0) =
    ∑ j : Fin (k+1), (if ((2*i+1)^(2^m)+(2*j.val+2)^(2^m)).Prime then (1:ℤ) else 0) * w j := by
  simp only [ite_mul,one_mul,zero_mul]

theorem main : H1 → H2 → H3 → OMA.R_OeisA71524_conjecture2_R1.H1 := by
  intro h1 h2 h3 m
  let F : ℕ → ℕ → ℤ := fun i j =>
    if ((2*i+1)^(2^m)+(2*j+2)^(2^m)).Prime then 1 else 0
  let good : ℕ → Prop := fun k => Matrix.det (fun i j : Fin k => F i.val j.val) ≠ 0
  obtain ⟨N,hN⟩ := h3 m
  have start : ∃ b : ℕ, N ≤ b ∧ good b := by
    by_cases hm : m = 0
    · obtain ⟨b,hb,h⟩ := h1 N
      refine ⟨b,hb,?_⟩
      have he : (fun i j : Fin b => F i.val j.val) =
          (fun i j : Fin b => if (2*(i.val+j.val)+3).Prime then (1:ℤ) else 0) := by
        funext i j
        simp only [F,hm,pow_zero,pow_one]
        rw [show 2*i.val+1+(2*j.val+2) = 2*(i.val+j.val)+3 by omega]
      unfold good
      rwa [he]
    · obtain ⟨b,hb,h⟩ := h2 m (by omega) N
      exact ⟨b,hb,by unfold good F; rwa [signedCount]⟩
  obtain ⟨b,hb,hgood⟩ := start
  have step (k : ℕ) (hk : b ≤ k) (hg : good k) : good (k+1) := by
    intro h
    obtain ⟨w,hw,hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
    have rows (i : ℕ) (hi : i < k+1) : ∑ j : Fin (k+1), F i j.val * w j = 0 :=
      congrFun hz ⟨i,hi⟩
    obtain ⟨j,hj,hwj,_⟩ := lastIndex (F := F) (Nat.le_succ k) hg w hw rows
    have hwlast : w (Fin.last k) ≠ 0 := by
      rwa [show Fin.last k = j by ext; simp; omega]
    apply hN k (le_trans hb hk) w hwlast
    · intro i hi
      rw [weighted]
      exact rows i (by omega)
    · rw [weighted]
      exact rows k (by omega)
  refine ⟨b,fun k hk => ?_⟩
  exact Nat.le_induction hgood step k (le_of_lt hk)

/-- Neither remaining condition strengthens the original target. -/
theorem necessary (h : OMA.R_OeisA71524_conjecture2_R1.H1) : H2 ∧ H3 := by
  constructor
  · intro m _ B
    obtain ⟨N,hN⟩ := h m
    refine ⟨N+B+1,by omega,?_⟩
    rw [← signedCount]
    exact hN _ (by omega)
  · intro m
    obtain ⟨N,hN⟩ := h m
    refine ⟨N,?_⟩
    intro k hk w hlast hpre hnew
    apply hN (k+1) (by omega)
    apply Matrix.exists_mulVec_eq_zero_iff.mp
    refine ⟨w,fun e => hlast (congrFun e _),funext fun i => ?_⟩
    change (∑ j : Fin (k+1), (if ((2*i.val+1)^(2^m)+(2*j.val+2)^(2^m)).Prime
      then (1:ℤ) else 0) * w j) = 0
    rw [← weighted]
    by_cases hi : i.val < k
    · exact hpre _ hi
    · rwa [show i.val = k by omega]

theorem criterion : OMA.R_OeisA71524_conjecture2_R1.H1 ↔ H2 ∧ H3 :=
  ⟨necessary,fun ⟨h2,h3⟩ => main cofinal h2 h3⟩

end OMA.R_OeisA71524_conjecture2_R1_H1_R1
