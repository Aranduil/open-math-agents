import OMAReductions.R_oeis_a218465_R1_H2_R1

/-! Sparse root certificates and a binary cyclotomic subfamily. -/
-- Credit: @kumagi
namespace OMA.R_oeis_a218465_R1_H2_R1_H2_R1

open Polynomial OMA.S_oeis_a218465
open scoped IntermediateField

theorem fixed {p : ℕ} [hp : Fact p.Prime] (K : Type) [Field K] [Algebra (ZMod p) K] :
    Nat.card {x : K // x ^ p = x} = p := by
  classical
  let R := (X ^ p - X : K[X]).roots.toFinset
  let into : {x : K // x ^ p = x} → R := fun x => ⟨x.val, by
    change x.val ∈ (X ^ p - X : K[X]).roots.toFinset
    rw [Multiset.mem_toFinset, mem_roots (FiniteField.X_pow_card_sub_X_ne_zero K hp.out.one_lt),
      IsRoot.def, eval_sub, eval_pow, eval_X, sub_eq_zero]
    exact x.property⟩
  have hin : Function.Injective into := fun _ _ h => Subtype.ext (congrArg (fun t : R => t.val) h)
  have := Finite.of_injective into hin
  apply le_antisymm
  · refine (Nat.card_le_card_of_injective into hin).trans ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans
      (FiniteField.X_pow_card_sub_X_natDegree_eq K hp.out.one_lt).le)
  · let f : ZMod p → {x : K // x ^ p = x} := fun x =>
      ⟨algebraMap (ZMod p) K x, by rw [← map_pow, ZMod.pow_card]⟩
    have hf : Function.Injective f := fun _ _ h =>
      (algebraMap (ZMod p) K).injective (congrArg Subtype.val h)
    simpa [Nat.card_eq_fintype_card, ZMod.card] using Nat.card_le_card_of_injective f hf

theorem cert {p : ℕ} [hp : Fact p.Prime] {f : (ZMod p)[X]} (hf : Irreducible f) :
    f ≠ 0 ∧ ¬ IsUnit f ∧
    (∀ g : Polynomial (ZMod p), ¬ IsUnit g → ¬ g * g ∣ f) ∧
    (∀ g : Polynomial (ZMod p), ¬ IsUnit g → g ∣ f → f.natDegree < 3 * g.natDegree) ∧
    (∀ m : ℕ, Nat.card {x : AdjoinRoot f // x ^ p = x} ≠ m * m) := by
  refine ⟨hf.ne_zero, hf.not_isUnit, fun g hg h => hg (hf.squarefree g h), ?_, ?_⟩
  · intro g hg hd
    have he := natDegree_eq_of_degree_eq (degree_eq_degree_of_associated
      ((hf.dvd_iff.mp hd).resolve_left hg))
    have := natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hf)
    omega
  · let _ : Fact (Irreducible f) := ⟨hf⟩
    rw [fixed (p := p) (AdjoinRoot f)]
    intro m hm
    have h := hp.out.isUnit_or_isUnit hm
    have he : m = 1 := Nat.isUnit_iff.mp (h.elim id id)
    rw [he,one_mul] at hm
    exact hp.out.ne_one hm

theorem recur (n : ℕ) : S (n+1) = S n * X + C ((2*(n+1)+1 : ℕ) : ℤ) := by
  unfold S
  rw [Finset.sum_range_succ, Finset.sum_mul, Nat.sub_self, pow_zero, mul_one]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  have h := Finset.mem_range.mp hk
  rw [show n+1-k = n-k+1 by omega, pow_succ, mul_assoc]

theorem deg (n : ℕ) {p : ℕ} [Fact p.Prime] :
    ((S n).map (Int.castRingHom (ZMod p))).natDegree = n := by
  induction n with
  | zero => simp [S]
  | succ n ih =>
    rw [recur, Polynomial.map_add, Polynomial.map_mul, map_X, map_C]
    have hne : (S n).map (Int.castRingHom (ZMod p)) ≠ 0 := by
      cases n with
      | zero => simp [S]
      | succ n => exact ne_zero_of_natDegree_gt (by omega : 0 < _)
    rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_mul_X hne, ih]
    rw [natDegree_C, natDegree_mul_X hne, ih]
    omega

theorem binary {n : ℕ} (h : (n+1).Prime) (ho : ¬ 2 ∣ n+1)
    (hd : orderOf (ZMod.unitOfCoprime 2 (Nat.prime_two.coprime_iff_not_dvd.mpr ho)) = n) :
    Irreducible ((S n).map (Int.castRingHom (ZMod 2))) := by
  let _ : Fact (n+1).Prime := ⟨h⟩
  apply ZMod.irreducible_of_dvd_cyclotomic_of_natDegree ho
  · apply dvd_of_eq
    rw [cyclotomic_prime, S, Polynomial.map_sum, ← Finset.sum_range_reflect
      (fun k => (X : (ZMod 2)[X])^k) (n+1)]
    apply Finset.sum_congr rfl
    intro k _
    have ht : (2 : ZMod 2) = 0 := by decide
    simp
    left
    simpa only [map_ofNat, map_zero] using congrArg (C : ZMod 2 →+* (ZMod 2)[X]) ht
  · rw [deg, hd]

theorem sparse {K : Type} [Field K] (n : ℕ) (z : K) :
    (z-1)^2 * aeval z (S n) =
      z^(n+1)*(z+1) - (2*(n : K)+3)*z + (2*(n : K)+1) := by
  induction n with
  | zero => simp [S]; ring
  | succ n ih =>
    rw [recur, map_add, map_mul, aeval_X, aeval_C, mul_add, ← mul_assoc, ih,
      pow_succ z (n+1)]
    simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_succ, algebraMap_int_eq, Int.coe_castRingHom]
    norm_num
    ring

theorem full_degree {p n : ℕ} [Fact p.Prime] (hn : 1 < n)
    (z : GaloisField p n)
    (h : ∀ q : ℕ, q.Prime → q ∣ n → z ^ (p^(n/q)) ≠ z) :
    (minpoly (ZMod p) z).natDegree = n := by
  classical
  have hz := Algebra.IsIntegral.isIntegral (R := ZMod p) z
  have hd := minpoly.degree_dvd hz
  rw [GaloisField.finrank p (by omega)] at hd
  obtain ⟨k,hk⟩ := hd
  by_cases he : k = 1
  · rw [he,mul_one] at hk
    exact hk.symm
  obtain ⟨q,hq,a,ha⟩ := Nat.exists_prime_and_dvd he
  apply (h q hq (dvd_trans (show q ∣ k from ⟨a,ha⟩) (dvd_of_mul_left_eq _ hk.symm))).elim
  have hdiv : n / q = (minpoly (ZMod p) z).natDegree * a :=
    Nat.div_eq_of_eq_mul_left hq.pos (hk.trans (by rw [ha]; ring))
  let F := (ZMod p)⟮z⟯
  let w : F := ⟨z,IntermediateField.mem_adjoin_simple_self _ _⟩
  have hf : Nat.card F = p ^ (minpoly (ZMod p) z).natDegree := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_eq_fintype_card, ZMod.card]
    rw [IntermediateField.adjoin.finrank hz]
  let _ := Fintype.ofFinite F
  have hw := FiniteField.pow_card w
  rw [← Nat.card_eq_fintype_card, hf] at hw
  have hs : z ^ (p^(minpoly (ZMod p) z).natDegree) = z := by
    change F.val w ^ _ = F.val w
    rw [← map_pow, hw]
  rw [hdiv,pow_mul]
  clear hdiv ha
  induction a with
  | zero => simp
  | succ a ih => rw [pow_succ, pow_mul, ih,hs]

theorem from_root {p n : ℕ} [Fact p.Prime] (hn : 1 < n) (z : GaloisField p n)
    (hz : z^(n+1)*(z+1) + (2*(n : GaloisField p n)+1) = (2*(n : GaloisField p n)+3)*z)
    (h : ∀ q : ℕ, q.Prime → q ∣ n → z ^ (p^(n/q)) ≠ z) :
    Irreducible ((S n).map (Int.castRingHom (ZMod p))) := by
  have h1 : z ≠ 1 := by
    obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd hn.ne'
    exact fun he => h q hq hd (by simp [he])
  have hs := sparse n z
  have he : aeval z (S n) = 0 := by
    apply (mul_eq_zero.mp (hs.trans (by linear_combination hz))).resolve_left
    exact pow_ne_zero _ (sub_ne_zero.mpr h1)
  have hd : minpoly (ZMod p) z ∣ (S n).map (Int.castRingHom (ZMod p)) := by
    apply minpoly.dvd
    rw [show Int.castRingHom (ZMod p) = algebraMap ℤ (ZMod p) from rfl,
      aeval_map_algebraMap]
    exact he
  have hne : (S n).map (Int.castRingHom (ZMod p)) ≠ 0 :=
    ne_zero_of_natDegree_gt (by rw [deg]; omega : 0 < _)
  exact (associated_of_dvd_of_natDegree_le hd hne
    (by rw [full_degree hn z h,deg])).irreducible
      (minpoly.irreducible (Algebra.IsIntegral.isIntegral z))

/-- In odd prime degree a single root outside the ground field suffices. -/
def H1 : Prop :=
  ∀ n : ℕ, n.Prime → 2 < n →
    ∃ p : ℕ, ∃ _ : Fact p.Prime, p < (n+1)*(n+2) ∧
    ∃ z : GaloisField p n,
      z^(n+1)*(z+1) + (2*(n : GaloisField p n)+1) = (2*(n : GaloisField p n)+3)*z ∧
      z^p ≠ z

/-- In composite degree, outside the binary cyclotomic case, only
the maximal proper subfields have to be excluded. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → ¬ n.Prime →
    (∀ _ : (n+1).Prime, ∀ h : ¬ 2 ∣ n+1,
      orderOf (ZMod.unitOfCoprime 2 (Nat.prime_two.coprime_iff_not_dvd.mpr h)) ≠ n) →
    ∃ p : ℕ, ∃ _ : Fact p.Prime, p < (n+1)*(n+2) ∧
    ∃ z : GaloisField p n,
      z^(n+1)*(z+1) + (2*(n : GaloisField p n)+1) = (2*(n : GaloisField p n)+3)*z ∧
      ∀ q : ℕ, q.Prime → q ∣ n → z ^ (p^(n/q)) ≠ z

theorem main : H1 → H2 → OMA.R_oeis_a218465_R1_H2_R1.H2 := by
  intro h1 h2 n hn
  have hb : 2 < (n+1)*(n+2) := by nlinarith
  by_cases he : n = 1
  · subst n
    refine ⟨2,inferInstance,hb,cert (irreducible_of_degree_eq_one ?_)⟩
    have hz : (S 1).map (Int.castRingHom (ZMod 2)) ≠ 0 :=
      ne_zero_of_natDegree_gt (by rw [deg]; decide : 0 < _)
    rw [degree_eq_natDegree hz, deg]
    rfl
  have hlt : 1 < n := by omega
  by_cases hb2 : ∃ _ : (n+1).Prime, ∃ h : ¬ 2 ∣ n+1,
      orderOf (ZMod.unitOfCoprime 2 (Nat.prime_two.coprime_iff_not_dvd.mpr h)) = n
  · obtain ⟨hp,ho,hd⟩ := hb2
    exact ⟨2,inferInstance,hb,cert (binary hp ho hd)⟩
  by_cases hpr : n.Prime
  · have hne : n ≠ 2 := by
      rintro rfl
      exact hb2 ⟨by decide, by decide, by
        apply orderOf_eq_prime (by decide)
        · decide⟩
    obtain ⟨p,hp,hb,z,hz,hnz⟩ := h1 n hpr (by omega)
    refine ⟨p,hp,hb,cert (from_root hlt z hz ?_)⟩
    intro q hq hd
    have hqn := (hpr.eq_one_or_self_of_dvd q hd).resolve_left hq.ne_one
    simpa [hqn, Nat.div_self (by omega : 0 < n)] using hnz
  · obtain ⟨p,hp,hb,z,hz,hnz⟩ := h2 n hlt hpr (fun hp h he => hb2 ⟨hp,h,he⟩)
    exact ⟨p,hp,hb,cert (from_root hlt z hz hnz)⟩

end OMA.R_oeis_a218465_R1_H2_R1_H2_R1
