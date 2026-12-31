import OMAStatements.S_mo_297486_c2
import Mathlib

namespace OMA.P_mo_297486_c2

open Finset OMA.S_mo_297486_c2

private lemma strict_upper_pow_zero {p n : ℕ} [Fact p.Prime]
    (N : Matrix (Fin n) (Fin n) (ZMod p)) (hN : ∀ i j : Fin n, j ≤ i → N i j = 0) :
    ∀ k : ℕ, ∀ i j : Fin n, j.val < i.val + k → (N ^ k) i j = 0 := by
  intro k
  induction k with
  | zero =>
    intro i j hij
    simp only [pow_zero, Matrix.one_apply, add_zero] at hij ⊢
    simp [show i ≠ j from fun h => by subst h; omega]
  | succ k ih =>
    intro i j hij
    rw [pow_succ, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun m _ => ?_
    by_cases hm : m.val < i.val + k
    · rw [ih i m hm, zero_mul]
    · rw [hN m j (Fin.le_def.mpr (by omega)), mul_zero]

private lemma card_upper_pairs (n : ℕ) :
    Fintype.card { q : Fin n × Fin n // q.1 < q.2 } = n * (n - 1) / 2 := by
  have h1 : Fintype.card { q : Fin n × Fin n // q.1 < q.2 } = (range n).sum (fun j => j) := by
    let S := (Finset.univ : Finset (Fin n × Fin n)).filter (fun q => q.1 < q.2)
    rw [Fintype.card_subtype]
    have hsplit : S = (Finset.univ : Finset (Fin n)).biUnion
        (fun j => ((Finset.univ : Finset (Fin n)).filter (· < j)).image (fun i => (i, j))) := by
      ext ⟨i, j⟩; simp [S]
    change S.card = (range n).sum (fun j => j)
    rw [hsplit, Finset.card_biUnion]
    · have hterm : ∀ j : Fin n, (((Finset.univ : Finset (Fin n)).filter (· < j)).image (fun i => (i, j))).card = j.val := by
        intro j
        rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
        have : (Finset.univ : Finset (Fin n)).filter (· < j) = Finset.Iio j := by ext i; simp
        rw [this, Fin.card_Iio]
      simp_rw [hterm]
      simp [Finset.sum_range]
    · intro j₁ _ j₂ _ hne
      refine Finset.disjoint_left.mpr fun q hq1 hq2 => ?_
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hq1 hq2
      obtain ⟨_, _, rfl⟩ := hq1
      obtain ⟨_, _, h⟩ := hq2
      exact hne (Prod.mk.inj h).2.symm
  rw [h1, Finset.sum_range_id]

private lemma card_unitriangular (p n : ℕ) [Fact p.Prime] :
    Nat.card (unitriangular n p) = p ^ (n * (n - 1) / 2) := by
  let e : unitriangular n p ≃ ({ q : Fin n × Fin n // q.1 < q.2 } → ZMod p) :=
    { toFun := fun g q => (g.val.val : Matrix (Fin n) (Fin n) (ZMod p)) q.val.1 q.val.2
      invFun := fun f =>
        let M : Matrix (Fin n) (Fin n) (ZMod p) :=
          fun i j => if i = j then 1 else if h : i < j then f ⟨(i, j), h⟩ else 0
        let N : Matrix (Fin n) (Fin n) (ZMod p) := M - 1
        have hN : ∀ i j : Fin n, j ≤ i → N i j = 0 := by
          intro i j hji
          by_cases he : i = j
          · subst he; change M i i - (1 : Matrix (Fin n) (Fin n) (ZMod p)) i i = 0; simp [M]
          · change M i j - (1 : Matrix (Fin n) (Fin n) (ZMod p)) i j = 0
            simp [M, he, not_lt.mpr hji]
        have hNn : N ^ n = 0 := by
          ext i j; exact strict_upper_pow_zero N hN n i j (by omega)
        let Minv : Matrix (Fin n) (Fin n) (ZMod p) :=
          ∑ k ∈ Finset.range n, (-(1 : Matrix (Fin n) (Fin n) (ZMod p)) * N) ^ k
        let negN : Matrix (Fin n) (Fin n) (ZMod p) := -N
        have hnegN_pow : negN ^ n = 0 := by
          have : ∀ k i j, j.val < i.val + k → (negN ^ k) i j = 0 :=
            strict_upper_pow_zero negN (fun i j hji => by simp [negN, hN i j hji])
          ext i j; exact this n i j (by omega)
        have hgeom_l : M * ∑ k ∈ Finset.range n, negN ^ k = 1 := by
          have hgeom : ∀ m : ℕ, (1 - negN) * ∑ k ∈ Finset.range m, negN ^ k = 1 - negN ^ m := by
            intro m; induction m with
            | zero => simp
            | succ m ih =>
              rw [Finset.sum_range_succ, mul_add, ih, sub_mul, one_mul, ← pow_succ']
              abel
          have h1 : 1 - negN = M := by simp [negN, N]
          rw [← h1, hgeom n, hnegN_pow, sub_zero]
        have hgeom_r : (∑ k ∈ Finset.range n, negN ^ k) * M = 1 := by
          have hgeom : ∀ m : ℕ, (∑ k ∈ Finset.range m, negN ^ k) * (1 - negN) = 1 - negN ^ m := by
            intro m; induction m with
            | zero => simp
            | succ m ih =>
              rw [Finset.sum_range_succ, add_mul, ih, mul_sub, mul_one, ← pow_succ]
              abel
          have h1 : 1 - negN = M := by simp [negN, N]
          rw [← h1, hgeom n, hnegN_pow, sub_zero]
        ⟨⟨M, ∑ k ∈ Finset.range n, negN ^ k, hgeom_l, hgeom_r⟩,
         ⟨fun i => by simp [M], fun i j hij => by simp [M, ne_of_gt hij, not_lt.mpr hij.le]⟩⟩
      left_inv := fun g => by
        apply Subtype.ext; apply Units.ext; ext i j
        dsimp
        by_cases he : i = j
        · subst he; simp [g.2.1 i]
        · by_cases hlt : i < j
          · simp [he, hlt]
          · have hgt : j < i := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm he)
            simp [he, hlt, g.2.2 i j hgt]
      right_inv := fun f => by
        funext ⟨⟨i, j⟩, h⟩
        simp [ne_of_lt h, h] }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, card_upper_pairs]

private lemma padicValNat_finset_prod {p : ℕ} (hp : Nat.Prime p) {ι : Type*} (s : Finset ι)
    (f : ι → ℕ) (hf : ∀ i ∈ s, f i ≠ 0) :
    padicValNat p (∏ i ∈ s, f i) = ∑ i ∈ s, padicValNat p (f i) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      padicValNat.mul (hf a (Finset.mem_insert_self a s))
        (Finset.prod_ne_zero_iff.mpr fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

private lemma card_GL_eq (p n : ℕ) [Fact p.Prime] :
    Nat.card (Matrix.GeneralLinearGroup (Fin n) (ZMod p)) =
      ∏ i : Fin n, (p ^ n - p ^ i.val) := by
  have : Fintype (ZMod p) := ZMod.fintype p
  rw [Matrix.card_GL_field]
  simp only [ZMod.card]

private lemma is_sylow_unitriangular (p n : ℕ) [Fact p.Prime] :
    ∃ P : Sylow p (Matrix.GeneralLinearGroup (Fin n) (ZMod p)),
      P.toSubgroup = unitriangular n p := by
  have hp : Nat.Prime p := Fact.out
  have hval : padicValNat p (Nat.card (Matrix.GeneralLinearGroup (Fin n) (ZMod p))) =
      n * (n - 1) / 2 := by
    rw [card_GL_eq p n]
    have hterm_ne : ∀ i : Fin n, p ^ n - p ^ i.val ≠ 0 := by
      intro i
      have := Nat.pow_lt_pow_right hp.one_lt i.isLt
      omega
    have hterm_val : ∀ i : Fin n, padicValNat p (p ^ n - p ^ i.val) = i.val := by
      intro i
      have hfac : p ^ n - p ^ i.val = p ^ i.val * (p ^ (n - i.val) - 1) := by
        rw [Nat.mul_sub_left_distrib, mul_one, ← pow_add, show i.val + (n - i.val) = n by omega]
      have hnd : ¬ p ∣ p ^ (n - i.val) - 1 := by
        intro hd
        have h1 : p ∣ p ^ (n - i.val) := dvd_pow_self p (by omega)
        have h2 : p ∣ 1 := by
          have : p ^ (n - i.val) - (p ^ (n - i.val) - 1) = 1 := by
            have := Nat.one_le_pow (n - i.val) p hp.pos; omega
          rw [← this]; exact Nat.dvd_sub h1 hd
        exact hp.not_dvd_one h2
      have hpos2 : p ^ (n - i.val) - 1 ≠ 0 := by
        have := Nat.pow_lt_pow_right hp.one_lt (show 0 < n - i.val by omega); simp at this; omega
      rw [hfac, padicValNat.mul (pow_ne_zero _ hp.ne_zero) hpos2, padicValNat.prime_pow,
        padicValNat.eq_zero_of_not_dvd hnd, add_zero]
    rw [padicValNat_finset_prod hp _ _ (fun i _ => hterm_ne i)]
    simp_rw [hterm_val]
    simpa [Finset.sum_range_id] using (Fin.sum_univ_eq_sum_range (fun j => j) n)
  have hcard : Nat.card (unitriangular n p) =
      p ^ (Nat.card (Matrix.GeneralLinearGroup (Fin n) (ZMod p))).factorization p := by
    rw [card_unitriangular, Nat.factorization_def _ hp, hval]
  exact ⟨Sylow.ofCard (unitriangular n p) hcard, rfl⟩

private lemma elem_pow_p_eq_one {p n : ℕ} [Fact p.Prime] (hnp : n < p) (g : unitriangular n p) :
    g ^ p = 1 := by
  have hp : Nat.Prime p := Fact.out
  apply Subtype.ext; apply Units.ext
  change (g.val.val : Matrix (Fin n) (Fin n) (ZMod p)) ^ p = 1
  set N : Matrix (Fin n) (Fin n) (ZMod p) := g.val.val - 1
  have hN : ∀ i j : Fin n, j ≤ i → N i j = 0 := by
    intro i j hji
    by_cases he : i = j
    · subst he; simp [N, g.2.1 i]
    · simp [N, g.2.2 i j (lt_of_le_of_ne hji (Ne.symm he)), he]
  have hNp : N ^ p = 0 := by
    ext i j; exact strict_upper_pow_zero N hN p i j (by omega)
  have hg_eq : (g.val.val : Matrix (Fin n) (Fin n) (ZMod p)) = 1 + N := by simp [N]
  rw [hg_eq, (Commute.one_left N).add_pow p]
  have hp1 : p = (p - 1) + 1 := by have := hp.two_le; omega
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_pow, mul_one, one_mul, Nat.choose_self, Nat.cast_one]
  conv_lhs =>
    arg 1
    rw [show Finset.range p = Finset.range (p - 1 + 1) from congrArg Finset.range hp1, Finset.sum_range_succ']
  simp only [Nat.sub_zero, pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, mul_one]
  rw [hNp, add_zero]
  have hzero_all : ∀ k ∈ range (p - 1),
      (p.choose (k + 1) : Matrix (Fin n) (Fin n) (ZMod p)) = 0 := by
    intro k hk
    have hk' : k < p - 1 := Finset.mem_range.mp hk
    have hcz : (p.choose (k + 1) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (hp.dvd_choose_self (by omega) (by have := hp.two_le; omega))
    ext i j; simp [Matrix.natCast_apply, hcz]
  rw [Finset.sum_eq_zero (fun k hk => by rw [hzero_all k hk, mul_zero]), zero_add]

private lemma card_comm_pairs_eq {G : Type*} [Group G] [Fintype G] [DecidableEq G] :
    Fintype.card { xy : G × G // xy.1 * xy.2 = xy.2 * xy.1 } =
      Nat.card G * Nat.card (ConjClasses G) := by
  classical
  have hsum : Fintype.card { xy : G × G // xy.1 * xy.2 = xy.2 * xy.1 } =
      ∑ x : G, Fintype.card (Subgroup.centralizer ({x} : Set G)) := by
    rw [Fintype.card_subtype]
    have hsplit : (Finset.univ : Finset (G × G)).filter (fun xy => xy.1 * xy.2 = xy.2 * xy.1) =
        Finset.univ.biUnion (fun x => (Finset.univ.filter (fun y => x * y = y * x)).image (fun y => (x, y))) := by
      ext ⟨x, y⟩; simp
    rw [hsplit, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), Fintype.card_subtype]
      congr 1; ext y; simp [Subgroup.mem_centralizer_iff]
    · intro x₁ _ x₂ _ hne
      refine Finset.disjoint_left.mpr fun q hq1 hq2 => ?_
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hq1 hq2
      obtain ⟨_, _, rfl⟩ := hq1
      obtain ⟨_, _, h⟩ := hq2
      exact hne (Prod.mk.inj h).1.symm
  rw [hsum]
  have hcent : ∀ x : G, (Fintype.card (Subgroup.centralizer ({x} : Set G)) : ℚ) =
      (Fintype.card G : ℚ) / (Fintype.card (ConjClasses.carrier (ConjClasses.mk x)) : ℚ) := by
    intro x
    have horb := MulAction.card_orbit_mul_card_stabilizer_eq_card_group (ConjAct G) x
    have hstab : Fintype.card (MulAction.stabilizer (ConjAct G) x) =
        Fintype.card (Subgroup.centralizer ({x} : Set G)) := by
      refine Fintype.card_congr ?_
      exact
        { toFun := fun ⟨g, hg⟩ => ⟨ConjAct.ofConjAct g, fun y hy => by
            simp only [Set.mem_singleton_iff] at hy; subst hy
            change ConjAct.ofConjAct g * y * (ConjAct.ofConjAct g)⁻¹ = y at hg
            exact (eq_mul_of_mul_inv_eq hg).symm⟩
          invFun := fun ⟨g, hg⟩ => ⟨ConjAct.toConjAct g, by
            change g * x * g⁻¹ = x
            have := hg x rfl
            exact mul_inv_eq_of_eq_mul this.symm⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    have horb_eq : Fintype.card (MulAction.orbit (ConjAct G) x) =
        Fintype.card (ConjClasses.carrier (ConjClasses.mk x)) := by
      refine Fintype.card_congr (Equiv.setCongr ?_)
      ext y; simp only [MulAction.mem_orbit_iff, ConjClasses.mem_carrier_iff_mk_eq,
        ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]
      constructor
      · rintro ⟨g, rfl⟩; exact ⟨(ConjAct.ofConjAct g)⁻¹, by rw [ConjAct.smul_def]; group⟩
      · rintro ⟨g, hg⟩; exact ⟨ConjAct.toConjAct g⁻¹, by rw [ConjAct.smul_def]; simp [← hg]; group⟩
    have hpos : (Fintype.card (ConjClasses.carrier (ConjClasses.mk x)) : ℚ) ≠ 0 := by
      have : Nonempty (ConjClasses.carrier (ConjClasses.mk x)) :=
        ⟨⟨x, by simp [ConjClasses.mem_carrier_iff_mk_eq]⟩⟩
      exact Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    rw [eq_div_iff hpos]
    rw [hstab, horb_eq, mul_comm] at horb
    have hcard_ca : Fintype.card (ConjAct G) = Fintype.card G :=
      Fintype.card_congr ConjAct.ofConjAct.toEquiv
    rw [hcard_ca] at horb
    exact_mod_cast horb
  have hQ : (∑ x : G, Fintype.card (Subgroup.centralizer ({x} : Set G)) : ℚ) =
      (Fintype.card G : ℚ) * (Fintype.card (ConjClasses G) : ℚ) := by
    push_cast
    simp_rw [hcent]
    rw [show (∑ x : G, (Fintype.card G : ℚ) / (Fintype.card (ConjClasses.carrier (ConjClasses.mk x)) : ℚ)) =
        (Fintype.card G : ℚ) * ∑ x : G, (Fintype.card (ConjClasses.carrier (ConjClasses.mk x)) : ℚ)⁻¹ by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => div_eq_mul_inv _ _]
    congr 1
    rw [← Finset.sum_fiberwise_of_maps_to (g := ConjClasses.mk) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    calc ∑ c : ConjClasses G, ∑ x ∈ Finset.univ.filter (fun x : G => ConjClasses.mk x = c),
            (Fintype.card (ConjClasses.carrier (ConjClasses.mk x)) : ℚ)⁻¹
        = ∑ c : ConjClasses G, (Fintype.card (ConjClasses.carrier c) : ℚ) *
            (Fintype.card (ConjClasses.carrier c) : ℚ)⁻¹ := by
          refine Finset.sum_congr rfl fun c _ => ?_
          have hcongr : ∀ x ∈ Finset.univ.filter (fun x : G => ConjClasses.mk x = c),
              (Fintype.card (ConjClasses.carrier (ConjClasses.mk x)) : ℚ)⁻¹ =
              (Fintype.card (ConjClasses.carrier c) : ℚ)⁻¹ := fun x hx => by
            rw [(Finset.mem_filter.mp hx).2]
          rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
          congr 2
          rw [← Fintype.card_subtype]
          exact Fintype.card_congr (Equiv.setCongr (by ext x; change ConjClasses.mk x = c ↔ _; simp [ConjClasses.mem_carrier_iff_mk_eq]))
      _ = ∑ _c : ConjClasses G, (1 : ℚ) := by
          refine Finset.sum_congr rfl fun c _ => mul_inv_cancel₀ ?_
          obtain ⟨x, rfl⟩ := ConjClasses.mk_surjective c
          have : Nonempty (ConjClasses.carrier (ConjClasses.mk x)) :=
            ⟨⟨x, by rw [ConjClasses.mem_carrier_iff_mk_eq]⟩⟩
          exact Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
      _ = (Fintype.card (ConjClasses G) : ℚ) := by simp
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact_mod_cast hQ

private lemma count_rank2_elem_abelian {G : Type*} [Group G] [Fintype G]
    (p : ℕ) [Fact p.Prime] (hexp : ∀ g : G, g ^ p = 1) :
    (Nat.card { H : Subgroup G // Nonempty (H ≃* Multiplicative (ZMod p × ZMod p)) } : ℚ) =
      ((Nat.card G : ℚ) * (Nat.card (ConjClasses G) : ℚ) - 1 -
        ((Nat.card G : ℚ) - 1) / ((p : ℚ) - 1) * ((p : ℚ) ^ 2 - 1)) /
        (((p : ℚ) ^ 2 - 1) * ((p : ℚ) ^ 2 - (p : ℚ))) := by
  classical
  have hp : Nat.Prime p := Fact.out
  have hp2 : 2 ≤ p := hp.two_le
  -- Homomorphism `Multiplicative (ZMod p × ZMod p) →* G` from a commuting pair `(x, y)`
  let mkHom : (x y : G) → x * y = y * x → Multiplicative (ZMod p × ZMod p) →* G :=
    fun x y hxy =>
      { toFun := fun v => x ^ (Multiplicative.toAdd v).1.val * y ^ (Multiplicative.toAdd v).2.val
        map_one' := by simp
        map_mul' := fun u v => by
          have hpow : ∀ (g : G) (a b : ZMod p), g ^ (a + b).val = g ^ a.val * g ^ b.val := by
            intro g a b
            have hd : (a + b).val = (a.val + b.val) % p := ZMod.val_add a b
            rw [hd, ← pow_add]
            have hmod : ∀ m : ℕ, g ^ (m % p) = g ^ m := by
              intro m
              conv_rhs => rw [← Nat.div_add_mod m p, pow_add, pow_mul, hexp g, one_pow, one_mul]
            exact hmod _
          change x ^ ((Multiplicative.toAdd u).1 + (Multiplicative.toAdd v).1).val *
              y ^ ((Multiplicative.toAdd u).2 + (Multiplicative.toAdd v).2).val =
            (x ^ (Multiplicative.toAdd u).1.val * y ^ (Multiplicative.toAdd u).2.val) *
              (x ^ (Multiplicative.toAdd v).1.val * y ^ (Multiplicative.toAdd v).2.val)
          rw [hpow x, hpow y]
          have hc : Commute (y ^ (Multiplicative.toAdd u).2.val) (x ^ (Multiplicative.toAdd v).1.val) :=
            ((show Commute x y from hxy).symm.pow_left _).pow_right _
          calc x ^ (Multiplicative.toAdd u).1.val * x ^ (Multiplicative.toAdd v).1.val *
                (y ^ (Multiplicative.toAdd u).2.val * y ^ (Multiplicative.toAdd v).2.val)
              = x ^ (Multiplicative.toAdd u).1.val *
                  (x ^ (Multiplicative.toAdd v).1.val * y ^ (Multiplicative.toAdd u).2.val) *
                  y ^ (Multiplicative.toAdd v).2.val := by group
            _ = x ^ (Multiplicative.toAdd u).1.val *
                  (y ^ (Multiplicative.toAdd u).2.val * x ^ (Multiplicative.toAdd v).1.val) *
                  y ^ (Multiplicative.toAdd v).2.val := by rw [hc.eq]
            _ = (x ^ (Multiplicative.toAdd u).1.val * y ^ (Multiplicative.toAdd u).2.val) *
                  (x ^ (Multiplicative.toAdd v).1.val * y ^ (Multiplicative.toAdd v).2.val) := by group }
  -- Helper: order of any non-identity element is `p`
  have hord_eq : ∀ g : G, g ≠ 1 → orderOf g = p := by
    intro g hg
    have hd : orderOf g ∣ p := orderOf_dvd_of_pow_eq_one (hexp g)
    rcases (Nat.dvd_prime hp).mp hd with h1 | hpp
    · exact absurd (orderOf_eq_one_iff.mp h1) hg
    · exact hpp
  -- Helper: range of `mkHom x y hxy` equals `Subgroup.closure {x, y}`
  have hrange_eq : ∀ (x y : G) (hxy : x * y = y * x),
      (mkHom x y hxy).range = Subgroup.closure ({x, y} : Set G) := by
    intro x y hxy
    apply le_antisymm
    · rintro g ⟨v, rfl⟩
      exact Subgroup.mul_mem _
        (Subgroup.pow_mem _ (Subgroup.subset_closure (by simp)) _)
        (Subgroup.pow_mem _ (Subgroup.subset_closure (by simp)) _)
    · rw [Subgroup.closure_le]
      intro g hg
      rcases hg with rfl | rfl
      · refine ⟨Multiplicative.ofAdd (1, 0), ?_⟩
        simp [mkHom, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hp.one_lt]
      · refine ⟨Multiplicative.ofAdd (0, 1), ?_⟩
        simp [mkHom, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hp.one_lt]
  -- Partition commuting pairs by `H = Subgroup.closure {x, y}` having card `1`, `p`, or `p ^ 2`
  let CP := { xy : G × G // xy.1 * xy.2 = xy.2 * xy.1 }
  let S1 := (Finset.univ : Finset CP).filter (fun xy => Fintype.card (Subgroup.closure ({xy.val.1, xy.val.2} : Set G)) = 1)
  let Sp := (Finset.univ : Finset CP).filter (fun xy => Fintype.card (Subgroup.closure ({xy.val.1, xy.val.2} : Set G)) = p)
  let Sp2 := (Finset.univ : Finset CP).filter (fun xy => Fintype.card (Subgroup.closure ({xy.val.1, xy.val.2} : Set G)) = p ^ 2)
  have hpart_card : ∀ xy : CP,
      Fintype.card (Subgroup.closure ({xy.val.1, xy.val.2} : Set G)) = 1 ∨
      Fintype.card (Subgroup.closure ({xy.val.1, xy.val.2} : Set G)) = p ∨
      Fintype.card (Subgroup.closure ({xy.val.1, xy.val.2} : Set G)) = p ^ 2 := by
    intro ⟨⟨x, y⟩, hxy⟩
    set H := (mkHom x y hxy).range
    have hH_eq : Subgroup.closure ({x, y} : Set G) = H := (hrange_eq x y hxy).symm
    rw [hH_eq]
    have hdvd : Fintype.card H ∣ p ^ 2 := by
      have h1 := Subgroup.card_mul_index (mkHom x y hxy).ker
      have hcard_dom : Fintype.card (Multiplicative (ZMod p × ZMod p)) = p ^ 2 := by
        simp [ZMod.card, sq]
      have hrange_idx : (mkHom x y hxy).ker.index = Fintype.card H := by
        rw [Subgroup.index_eq_card, ← Nat.card_eq_fintype_card]
        exact Nat.card_congr (QuotientGroup.quotientKerEquivRange (mkHom x y hxy)).toEquiv
      rw [← hrange_idx]
      refine ⟨Nat.card (mkHom x y hxy).ker, ?_⟩
      rw [mul_comm, h1, Nat.card_eq_fintype_card, hcard_dom]
    have h_eq : ∀ (inst : Fintype H), @Fintype.card H inst = Nat.card H := fun inst =>
      (@Nat.card_eq_fintype_card H inst).symm
    have hndvd : Nat.card H ∣ p ^ 2 := by
      rwa [Nat.card_eq_fintype_card (α := H)]
    obtain ⟨k, hk, hcard⟩ := (Nat.dvd_prime_pow hp).mp hndvd
    have hcases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · left; exact (h_eq _).trans (by rw [hcard, pow_zero])
    · right; left; exact (h_eq _).trans (by rw [hcard, pow_one])
    · right; right; exact (h_eq _).trans hcard
  have htot : Fintype.card CP = S1.card + Sp.card + Sp2.card := by
    have hdisj12 : Disjoint S1 Sp := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
    have hdisj123 : Disjoint (S1 ∪ Sp) Sp2 := Finset.disjoint_left.mpr fun x hx h3 => by
      simp only [Finset.mem_union, S1, Sp, Sp2, Finset.mem_filter] at hx h3
      rcases hx with ⟨_, h1⟩ | ⟨_, h2⟩ <;> nlinarith
    have hunion : S1 ∪ Sp ∪ Sp2 = Finset.univ := by
      ext xy; simp only [Finset.mem_union, S1, Sp, Sp2, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      rcases hpart_card xy with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    rw [← Finset.card_univ, ← hunion, Finset.card_union_of_disjoint hdisj123, Finset.card_union_of_disjoint hdisj12]
  -- Count `S1` = 1
  have hS1 : S1.card = 1 := by
    have : S1 = {⟨(1, 1), by simp⟩} := by
      ext ⟨⟨x, y⟩, hxy⟩
      simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro h1
        have hbot : Subgroup.closure ({x, y} : Set G) = ⊥ :=
          Subgroup.eq_bot_of_card_eq (Subgroup.closure ({x, y} : Set G)) (by rw [Nat.card_eq_fintype_card]; exact h1)
        have hx : x = 1 := Subgroup.mem_bot.mp (hbot ▸ Subgroup.subset_closure (by simp))
        have hy : y = 1 := Subgroup.mem_bot.mp (hbot ▸ Subgroup.subset_closure (by simp))
        exact Subtype.ext (Prod.ext hx hy)
      · intro he
        have hx : x = 1 := congrArg (fun q => q.val.1) he
        have hy : y = 1 := congrArg (fun q => q.val.2) he
        have hcl_bot : Subgroup.closure ({x, y} : Set G) = ⊥ := by
          have : ({x, y} : Set G) = {1, 1} := by rw [hx, hy]
          rw [this]; simp
        exact (@Fintype.card_eq_one_iff (↥(Subgroup.closure ({x, y} : Set G))) _).mpr
          ⟨⟨1, Subgroup.one_mem _⟩, fun ⟨a, ha⟩ => Subtype.ext (Subgroup.mem_bot.mp (hcl_bot ▸ ha))⟩
    rw [this, Finset.card_singleton]
  -- Count subgroups of order `p`: `|(G \ {1})| / (p - 1)`
  let E1 := { H : Subgroup G // Fintype.card H = p }
  have hE1_card : Fintype.card E1 * (p - 1) = Fintype.card G - 1 := by
    have hsplit : (Finset.univ.filter (fun g : G => g ≠ 1)) =
        Finset.univ.biUnion (fun H : E1 => Finset.univ.filter (fun g : G => g ∈ H.val ∧ g ≠ 1)) := by
      ext g
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      constructor
      · intro hg
        have hc : Fintype.card (Subgroup.zpowers g) = p := by
          rw [← Nat.card_eq_fintype_card, Nat.card_zpowers, hord_eq g hg]
        exact ⟨⟨Subgroup.zpowers g, hc⟩, Subgroup.mem_zpowers g, hg⟩
      · rintro ⟨_, _, hg⟩; exact hg
    have hdisj : (↑(Finset.univ : Finset E1) : Set E1).PairwiseDisjoint
        (fun H : E1 => Finset.univ.filter (fun g : G => g ∈ H.val ∧ g ≠ 1)) := by
      intro H1 _ H2 _ hne
      refine Finset.disjoint_left.mpr fun g h1 h2 => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      have hzp1 : Subgroup.zpowers g = H1.val := by
        apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr h1.1)
        rw [Nat.card_zpowers, hord_eq g h1.2, Nat.card_eq_fintype_card (α := H1.val), H1.2]
      have hzp2 : Subgroup.zpowers g = H2.val := by
        apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr h2.1)
        rw [Nat.card_zpowers, hord_eq g h2.2, Nat.card_eq_fintype_card (α := H2.val), H2.2]
      exact hne (Subtype.ext (hzp1.symm.trans hzp2))
    have hcard_each : ∀ H : E1, (Finset.univ.filter (fun g : G => g ∈ H.val ∧ g ≠ 1)).card = p - 1 := by
      intro H
      have : (Finset.univ.filter (fun g : G => g ∈ H.val ∧ g ≠ 1)).card =
          (Finset.univ.filter (fun g : H.val => g ≠ 1)).card := by
        rw [← Fintype.card_subtype, ← Fintype.card_subtype]
        exact Fintype.card_congr
          { toFun := fun ⟨g, hg, hne⟩ => ⟨⟨g, hg⟩, fun h => hne (congrArg Subtype.val h)⟩
            invFun := fun ⟨⟨g, hg⟩, hne⟩ => ⟨g, hg, fun h => hne (Subtype.ext h)⟩
            left_inv := fun ⟨_, _, _⟩ => rfl
            right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
      rw [this, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, H.2]
    have hleft : (Finset.univ.filter (fun g : G => g ≠ 1)).card = Fintype.card G - 1 := by
      rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    rw [← hleft, hsplit, Finset.card_biUnion hdisj]
    simp_rw [hcard_each]
    simp
  -- Count `Sp = |E1| * (p^2 - 1)`
  have hSp : Sp.card = Fintype.card E1 * (p ^ 2 - 1) := by
    have hsplit : Sp = Finset.univ.biUnion
        (fun H : E1 => Finset.univ.filter (fun xy : CP => Subgroup.closure ({xy.val.1, xy.val.2} : Set G) = H.val)) := by
      ext xy
      simp only [Sp, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      exact ⟨fun h => ⟨⟨_, h⟩, rfl⟩, fun ⟨H, hH⟩ => by rw [hH, H.2]⟩
    have hdisj : (↑(Finset.univ : Finset E1) : Set E1).PairwiseDisjoint
        (fun H : E1 => Finset.univ.filter (fun xy : CP => Subgroup.closure ({xy.val.1, xy.val.2} : Set G) = H.val)) := by
      intro H1 _ H2 _ hne
      exact Finset.disjoint_left.mpr fun _ h1 h2 =>
        hne (Subtype.ext ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
    have hcard_each : ∀ H : E1,
        (Finset.univ.filter (fun xy : CP => Subgroup.closure ({xy.val.1, xy.val.2} : Set G) = H.val)).card =
        p ^ 2 - 1 := by
      intro H
      have hcommH : ∀ a b : H.val, a.val * b.val = b.val * a.val := by
        have : Fact (Nat.Prime p) := ⟨hp⟩
        have hcyc : IsCyclic H.val := isCyclic_of_prime_card (by rw [Nat.card_eq_fintype_card, H.2])
        obtain ⟨g, hg⟩ := hcyc.exists_generator
        intro a b
        obtain ⟨ma, hma⟩ := hg a
        obtain ⟨mb, hmb⟩ := hg b
        have ha : a.val = g.val ^ ma := by rw [← hma]; exact Subgroup.coe_zpow H.val g ma
        have hb : b.val = g.val ^ mb := by rw [← hmb]; exact Subgroup.coe_zpow H.val g mb
        rw [ha, hb, ← zpow_add, add_comm, zpow_add]
      have heq : (Finset.univ.filter (fun xy : CP => Subgroup.closure ({xy.val.1, xy.val.2} : Set G) = H.val)).card =
          (Finset.univ.filter (fun ab : H.val × H.val => ab ≠ (1, 1))).card := by
        rw [← Fintype.card_subtype, ← Fintype.card_subtype]
        refine Fintype.card_congr
          { toFun := fun ⟨⟨⟨x, y⟩, _⟩, hcl⟩ =>
              ⟨(⟨x, hcl ▸ Subgroup.subset_closure (by simp)⟩,
                ⟨y, hcl ▸ Subgroup.subset_closure (by simp)⟩), by
                intro he
                have hx : x = 1 := congrArg (fun p => p.1.val) he
                have hy : y = 1 := congrArg (fun p => p.2.val) he
                have hcl' : Subgroup.closure ({x, y} : Set G) = H.val := hcl
                have hset1 : ({x, y} : Set G) = {1, 1} := by rw [hx, hy]
                rw [hset1] at hcl'
                have : Fintype.card H.val = 1 := by
                  have hHbot : H.val = ⊥ := by
                    rw [← hcl', show Subgroup.closure ({(1 : G), 1} : Set G) = ⊥ by simp]
                  exact (@Fintype.card_eq_one_iff (↥H.val) _).mpr
                    ⟨⟨1, Subgroup.one_mem _⟩, fun ⟨z, hz⟩ => Subtype.ext (Subgroup.mem_bot.mp (hHbot ▸ hz))⟩
                have := H.2; omega⟩
            invFun := fun ⟨⟨a, b⟩, hne⟩ =>
              ⟨⟨(a.val, b.val), hcommH a b⟩, by
                have hle : Subgroup.closure ({a.val, b.val} : Set G) ≤ H.val := by
                  rw [Subgroup.closure_le]; intro g hg; rcases hg with rfl | rfl <;> exact Subtype.coe_prop _
                have hnot1 : a.val ≠ 1 ∨ b.val ≠ 1 := by
                  by_contra h; push Not at h; exact hne (Prod.ext (Subtype.ext h.1) (Subtype.ext h.2))
                have hgt1 : 1 < Nat.card (Subgroup.closure ({a.val, b.val} : Set G)) := by
                  rcases hnot1 with ha | hb
                  · have hmem : a.val ∈ Subgroup.closure ({a.val, b.val} : Set G) := Subgroup.subset_closure (by simp)
                    exact Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨Nat.card_pos.ne', fun hc =>
                      ha (Subgroup.mem_bot.mp (Subgroup.eq_bot_of_card_eq _ hc ▸ hmem))⟩
                  · have hmem : b.val ∈ Subgroup.closure ({a.val, b.val} : Set G) := Subgroup.subset_closure (by simp)
                    exact Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨Nat.card_pos.ne', fun hc =>
                      hb (Subgroup.mem_bot.mp (Subgroup.eq_bot_of_card_eq _ hc ▸ hmem))⟩
                have hdvd : Nat.card (Subgroup.closure ({a.val, b.val} : Set G)) ∣ p := by
                  have := Subgroup.card_subgroup_dvd_card
                    (Subgroup.subgroupOf (Subgroup.closure ({a.val, b.val} : Set G)) H.val)
                  have hc1 : Nat.card (Subgroup.subgroupOf (Subgroup.closure ({a.val, b.val} : Set G)) H.val) =
                      Nat.card (Subgroup.closure ({a.val, b.val} : Set G)) :=
                    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv
                  rw [hc1] at this
                  rw [Nat.card_eq_fintype_card (α := ↥H.val), H.2] at this
                  exact this
                have hceq : Nat.card (Subgroup.closure ({a.val, b.val} : Set G)) = p :=
                  ((Nat.dvd_prime hp).mp hdvd).resolve_left (by omega)
                exact Subgroup.eq_of_le_of_card_ge hle (by rw [hceq, Nat.card_eq_fintype_card, H.2])⟩
            left_inv := fun ⟨_, _⟩ => rfl
            right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
      rw [heq, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_prod, H.2, sq]
    rw [hsplit, Finset.card_biUnion hdisj]
    simp_rw [hcard_each]
    simp
  -- Count `Sp2 = |E2| * (p^2 - 1) * (p^2 - p)`
  let E2 := { H : Subgroup G // Nonempty (H ≃* Multiplicative (ZMod p × ZMod p)) }
  have hSp2 : Sp2.card = Fintype.card E2 * ((p ^ 2 - 1) * (p ^ 2 - p)) := by
    have hcard_E2 : ∀ H : E2, Fintype.card H.val = p ^ 2 := by
      intro ⟨H, ⟨e⟩⟩
      rw [Fintype.card_congr e.toEquiv]; simp [ZMod.card, sq]
    have hsplit : Sp2 = Finset.univ.biUnion
        (fun H : E2 => Finset.univ.filter (fun xy : CP => Subgroup.closure ({xy.val.1, xy.val.2} : Set G) = H.val)) := by
      ext ⟨⟨x, y⟩, hxy⟩
      simp only [Sp2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      constructor
      · intro hc
        have hsurj : Function.Surjective (mkHom x y hxy).rangeRestrict :=
          (mkHom x y hxy).rangeRestrict_surjective
        have hcard_eq : Nat.card (mkHom x y hxy).range =
            Nat.card (Multiplicative (ZMod p × ZMod p)) := by
          rw [hrange_eq x y hxy, Nat.card_eq_fintype_card, hc, Nat.card_eq_fintype_card]
          simp [ZMod.card, sq]
        have hbij : Function.Bijective (mkHom x y hxy).rangeRestrict := by
          rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hcard_eq
          exact (Fintype.bijective_iff_surjective_and_card _).mpr ⟨hsurj, hcard_eq.symm⟩
        let e := (MulEquiv.ofBijective (mkHom x y hxy).rangeRestrict hbij).trans
          (MulEquiv.subgroupCongr (hrange_eq x y hxy))
        exact ⟨⟨Subgroup.closure ({x, y} : Set G), ⟨e.symm⟩⟩, rfl⟩
      · rintro ⟨H, hH⟩; rw [hH, hcard_E2 H]
    have hdisj : (↑(Finset.univ : Finset E2) : Set E2).PairwiseDisjoint
        (fun H : E2 => Finset.univ.filter (fun xy : CP => Subgroup.closure ({xy.val.1, xy.val.2} : Set G) = H.val)) := by
      intro H1 _ H2 _ hne
      exact Finset.disjoint_left.mpr fun _ h1 h2 =>
        hne (Subtype.ext ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
    have hcard_each : ∀ H : E2,
        (Finset.univ.filter (fun xy : CP => Subgroup.closure ({xy.val.1, xy.val.2} : Set G) = H.val)).card =
        (p ^ 2 - 1) * (p ^ 2 - p) := by
      intro ⟨H, ⟨e⟩⟩
      have hcommH : ∀ a b : H, a.val * b.val = b.val * a.val := fun a b => by
        have := e.injective (show e (a * b) = e (b * a) by rw [map_mul, map_mul, mul_comm])
        exact congrArg Subtype.val this
      have hcard_le_sub : ∀ {K L : Subgroup G}, K ≤ L → Nat.card K ≤ Nat.card L := fun {K L} hkl => by
        have hd := Subgroup.card_subgroup_dvd_card (K.subgroupOf L)
        rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hkl).toEquiv] at hd
        exact Nat.le_of_dvd Nat.card_pos hd
      have hbij_gen :
          (Finset.univ.filter (fun xy : CP => Subgroup.closure ({xy.val.1, xy.val.2} : Set G) = H)).card =
          (Finset.univ.filter (fun ab : H × H => ab.1 ≠ 1 ∧ ab.2 ∉ Subgroup.zpowers ab.1)).card := by
        rw [← Fintype.card_subtype, ← Fintype.card_subtype]
        refine Fintype.card_congr
          { toFun := fun ⟨⟨⟨x, y⟩, _⟩, hcl⟩ =>
              let a : H := ⟨x, hcl ▸ Subgroup.subset_closure (by simp)⟩
              let b : H := ⟨y, hcl ▸ Subgroup.subset_closure (by simp)⟩
              ⟨(a, b),
                by
                  intro ha1
                  have hx : x = 1 := congrArg Subtype.val ha1
                  have hle : Subgroup.closure ({x, y} : Set G) ≤ Subgroup.zpowers y := by
                    rw [Subgroup.closure_le]; intro g hg; rcases hg with rfl | rfl
                    · rw [hx]; exact Subgroup.one_mem _
                    · exact Subgroup.mem_zpowers g
                  have hcard_le : Nat.card (Subgroup.closure ({x, y} : Set G)) ≤ p := by
                    have hzy : Nat.card (Subgroup.zpowers y) ≤ p := by
                      rw [Nat.card_zpowers]; exact Nat.le_of_dvd hp.pos (orderOf_dvd_of_pow_eq_one (hexp y))
                    exact (hcard_le_sub hle).trans hzy
                  rw [hcl, Nat.card_eq_fintype_card, hcard_E2 ⟨H, ⟨e⟩⟩] at hcard_le
                  nlinarith,
                by
                  intro hmem
                  have hle : Subgroup.closure ({x, y} : Set G) ≤ Subgroup.zpowers x := by
                    rw [Subgroup.closure_le]; intro g hg; rcases hg with rfl | rfl
                    · exact Subgroup.mem_zpowers g
                    · obtain ⟨k, hk⟩ := hmem; exact ⟨k, congrArg Subtype.val hk⟩
                  have hcard_le : Nat.card (Subgroup.closure ({x, y} : Set G)) ≤ p := by
                    have hzx : Nat.card (Subgroup.zpowers x) ≤ p := by
                      rw [Nat.card_zpowers]; exact Nat.le_of_dvd hp.pos (orderOf_dvd_of_pow_eq_one (hexp x))
                    exact (hcard_le_sub hle).trans hzx
                  rw [hcl, Nat.card_eq_fintype_card, hcard_E2 ⟨H, ⟨e⟩⟩] at hcard_le
                  nlinarith⟩
            invFun := fun ⟨⟨a, b⟩, ha, hba⟩ =>
              ⟨⟨(a.val, b.val), hcommH a b⟩,
                by
                  have hle : Subgroup.closure ({a.val, b.val} : Set G) ≤ H := by
                    rw [Subgroup.closure_le]; intro g hg; rcases hg with rfl | rfl <;> exact Subtype.coe_prop _
                  have hlt : Nat.card (Subgroup.zpowers a.val) < Nat.card (Subgroup.closure ({a.val, b.val} : Set G)) := by
                    have hsub : Subgroup.zpowers a.val ≤ Subgroup.closure ({a.val, b.val} : Set G) :=
                      Subgroup.zpowers_le.mpr (Subgroup.subset_closure (by simp))
                    have hne : Subgroup.zpowers a.val ≠ Subgroup.closure ({a.val, b.val} : Set G) := by
                      intro heq
                      have hmb : b.val ∈ Subgroup.zpowers a.val := heq ▸ Subgroup.subset_closure (by simp)
                      obtain ⟨k, hk⟩ := hmb
                      exact hba ⟨k, Subtype.ext hk⟩
                    exact lt_of_le_of_ne (hcard_le_sub hsub) (fun hc =>
                      hne (Subgroup.eq_of_le_of_card_ge hsub hc.ge))
                  have hza : Nat.card (Subgroup.zpowers a.val) = p := by
                    rw [Nat.card_zpowers, hord_eq a.val (fun h => ha (Subtype.ext h))]
                  have hdvd : Nat.card (Subgroup.closure ({a.val, b.val} : Set G)) ∣ p ^ 2 := by
                    have := Subgroup.card_subgroup_dvd_card
                      (Subgroup.subgroupOf (Subgroup.closure ({a.val, b.val} : Set G)) H)
                    have hc1 : Nat.card (Subgroup.subgroupOf (Subgroup.closure ({a.val, b.val} : Set G)) H) =
                        Nat.card (Subgroup.closure ({a.val, b.val} : Set G)) :=
                      Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv
                    rw [hc1, Nat.card_eq_fintype_card (α := ↥H), hcard_E2 ⟨H, ⟨e⟩⟩] at this
                    exact this
                  obtain ⟨k, hk, hck⟩ := (Nat.dvd_prime_pow hp).mp hdvd
                  rw [hza, hck] at hlt
                  have hk2 : k = 2 := by
                    interval_cases k
                    · simp at hlt; omega
                    · simp at hlt
                    · rfl
                  subst hk2
                  exact Subgroup.eq_of_le_of_card_ge hle (by rw [hck, Nat.card_eq_fintype_card (α := ↥H), hcard_E2 ⟨H, ⟨e⟩⟩])⟩
            left_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ => rfl
            right_inv := fun ⟨⟨_, _⟩, _, _⟩ => rfl }
      rw [hbij_gen]
      have hsplit2 : (Finset.univ.filter (fun ab : H × H => ab.1 ≠ 1 ∧ ab.2 ∉ Subgroup.zpowers ab.1)) =
          (Finset.univ.filter (fun a : H => a ≠ 1)).biUnion
            (fun a => (Finset.univ.filter (fun b : H => b ∉ Subgroup.zpowers a)).image (fun b => (a, b))) := by
        ext ⟨a, b⟩; simp
      rw [hsplit2, Finset.card_biUnion]
      · have hterm : ∀ a ∈ Finset.univ.filter (fun a : H => a ≠ 1),
            ((Finset.univ.filter (fun b : H => b ∉ Subgroup.zpowers a)).image (fun b => (a, b))).card =
            p ^ 2 - p := by
          intro a ha
          have ha_ne : a ≠ 1 := (Finset.mem_filter.mp ha).2
          rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
          have hcomp : (Finset.univ.filter (fun b : H => b ∉ Subgroup.zpowers a)).card +
              (Finset.univ.filter (fun b : H => b ∈ Subgroup.zpowers a)).card = Fintype.card H := by
            rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1 h2)]
            convert Finset.card_univ
            ext b; simp; exact (em _).symm
          have hza_card : (Finset.univ.filter (fun b : H => b ∈ Subgroup.zpowers a)).card = p := by
            rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Nat.card_zpowers]
            have : orderOf a.val = p := hord_eq a.val (fun h => ha_ne (Subtype.ext h))
            rwa [Subgroup.orderOf_coe] at this
          rw [hcard_E2 ⟨H, ⟨e⟩⟩, hza_card] at hcomp
          omega
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul,
          Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          hcard_E2 ⟨H, ⟨e⟩⟩]
      · intro a₁ _ a₂ _ hne
        refine Finset.disjoint_left.mpr fun q h1 h2 => ?_
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        obtain ⟨_, _, rfl⟩ := h1
        obtain ⟨_, _, h⟩ := h2
        exact hne (Prod.mk.inj h).1.symm
    rw [hsplit, Finset.card_biUnion hdisj]
    simp_rw [hcard_each]
    simp
  -- Combine into the exact rational identity
  have hcp := card_comm_pairs_eq (G := G)
  have hnat : Fintype.card E2 * ((p ^ 2 - 1) * (p ^ 2 - p)) +
      Fintype.card E1 * (p ^ 2 - 1) + 1 = Nat.card G * Nat.card (ConjClasses G) := by
    have : Fintype.card CP = Nat.card G * Nat.card (ConjClasses G) := hcp
    rw [← this, htot, hS1, hSp, hSp2]; ring
  have hE1_Q : (Fintype.card E1 : ℚ) = ((Nat.card G : ℚ) - 1) / ((p : ℚ) - 1) := by
    have hp1 : (p : ℚ) - 1 ≠ 0 := by
      have : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp2
      linarith
    rw [eq_div_iff hp1, Nat.card_eq_fintype_card]
    have h1 : 1 ≤ Fintype.card G := Fintype.card_pos
    have h1p : 1 ≤ p := by omega
    zify [h1, h1p] at hE1_card ⊢
    exact_mod_cast hE1_card
  have hden_pos : ((p : ℚ) ^ 2 - 1) * ((p : ℚ) ^ 2 - (p : ℚ)) ≠ 0 := by
    have hpq : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp2
    exact mul_ne_zero (by nlinarith) (by nlinarith)
  rw [Nat.card_eq_fintype_card, eq_div_iff hden_pos, ← hE1_Q]
  have h1p2 : 1 ≤ p ^ 2 := by nlinarith
  have hpp2 : p ≤ p ^ 2 := by nlinarith
  have hnatQ : (Fintype.card E2 : ℚ) * (((p : ℚ) ^ 2 - 1) * ((p : ℚ) ^ 2 - (p : ℚ))) +
      (Fintype.card E1 : ℚ) * ((p : ℚ) ^ 2 - 1) + 1 =
      (Nat.card G : ℚ) * (Nat.card (ConjClasses G) : ℚ) := by
    have : (Fintype.card E2 : ℚ) * ((p ^ 2 - 1 : ℕ) : ℚ) * ((p ^ 2 - p : ℕ) : ℚ) +
        (Fintype.card E1 : ℚ) * ((p ^ 2 - 1 : ℕ) : ℚ) + 1 =
        (Nat.card G : ℚ) * (Nat.card (ConjClasses G) : ℚ) := by
      have h' : Fintype.card E2 * (p ^ 2 - 1) * (p ^ 2 - p) + Fintype.card E1 * (p ^ 2 - 1) + 1 =
          Nat.card G * Nat.card (ConjClasses G) := by linarith
      exact_mod_cast h'
    rw [Nat.cast_sub h1p2, Nat.cast_sub hpp2] at this
    push_cast at this
    linarith
  linarith

end OMA.P_mo_297486_c2

theorem OMA.solution : type_of% @OMA.S_mo_297486_c2.main := by
  intro p n _
  open OMA.P_mo_297486_c2 OMA.S_mo_297486_c2 in
  refine ⟨card_unitriangular p n, is_sylow_unitriangular p n, fun hnp => ?_⟩
  let : Fintype (unitriangular n p) := Fintype.ofFinite _
  exact count_rank2_elem_abelian p (elem_pow_p_eq_one hnp)
