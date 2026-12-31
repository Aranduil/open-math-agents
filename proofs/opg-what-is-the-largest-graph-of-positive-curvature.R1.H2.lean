import OMAReductions.R_opg_what_is_the_largest_graph_of_positive_curvature_R1

-- Step opg-what-is-the-largest-graph-of-positive-curvature.R1.H2: hypothesis H2 of reduction opg-what-is-the-largest-graph-of-positive-curvature.R1
-- Credit: @Qwert-ly
-- H2 := ∀ (n : ℕ) (G : SimpleGraph (Fin n)), IsPCC G → n ≤ 208

-- First bound the face sizes by distributing curvature to the boundaries
-- of faces of size at least 42. Then check an integer discharging certificate.
-- A vertex pays its corner charges out of 1000000 times its curvature,
-- keeping 9580. Each face breaks even after transfers across its edges.
-- Since opposite transfers cancel, Gauss–Bonnet gives 9580 * n ≤ 2000000.

open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature
namespace PCC

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/opg-what-is-the-largest-graph-of-positive-curvature.R2.H2.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/opg-what-is-the-largest-graph-of-positive-curvature.R2.H3.R2.lean (via LTS Wiki)
theorem sum_face_contributions {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (r : Equiv.Perm G.Dart) :
    ∑ d, (faceSize r d : ℚ)⁻¹ = Nat.card (Quot (faceSuccessor r).SameCycle) := by
  classical
  let p := faceSuccessor r
  let Q := Quotient (Equiv.Perm.SameCycle.setoid p)
  let q : G.Dart → Q := Quotient.mk _
  let : Finite Q := Finite.of_surjective q Quotient.mk_surjective
  let : Fintype Q := Fintype.ofFinite _
  let fiber (a : Q) := Finset.univ.filter fun d => q d = a
  have size (d : G.Dart) : faceSize r d = (fiber (q d)).card := by
    unfold faceSize
    have eqv := Equiv.subtypeEquivRight (fun e : G.Dart =>
      show p.SameCycle d e ↔ q e = q d from
        ⟨fun h => (Quotient.sound h).symm, fun h => Quotient.exact h.symm⟩)
    rw [Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp_rw [size]
  rw [← Finset.sum_fiberwise Finset.univ q]
  have one (a : Q) : ∑ d ∈ fiber a, ((fiber (q d)).card : ℚ)⁻¹ = 1 := by
    have hn : (fiber a).Nonempty := by
      obtain ⟨d, rfl⟩ := Quotient.mk_surjective a
      exact ⟨d, by simp [fiber, q]⟩
    calc
      _ = ∑ _d ∈ fiber a, ((fiber a).card : ℚ)⁻¹ := by
        apply Finset.sum_congr rfl
        intro d hd
        rw [(Finset.mem_filter.mp hd).2]
      _ = 1 := by
        have hpos : (0 : ℚ) < (fiber a).card := by exact_mod_cast hn.card_pos
        simp [nsmul_eq_mul, ne_of_gt hpos]
  change ∑ a, (∑ d ∈ fiber a, ((fiber (q d)).card : ℚ)⁻¹) = (Nat.card Q : ℚ)
  simp [one, Nat.card_eq_fintype_card]

theorem gaussBonnet {n : ℕ} (G : SimpleGraph (Fin n)) (r : Equiv.Perm G.Dart)
    (h : n + Nat.card (Quot (faceSuccessor r).SameCycle) = Nat.card G.edgeSet + 2) :
    ∑ v, curvature r v = 2 := by
  classical
  have hand : ∑ v, (Nat.card (G.neighborSet v) : ℚ) = 2 * (Nat.card G.edgeSet : ℚ) := by
    exact_mod_cast (by simpa only [Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree,
      G.edgeFinset_card] using G.sum_degrees_eq_twice_card_edges :
      ∑ v, Nat.card (G.neighborSet v) = 2 * Nat.card G.edgeSet)
  have euler : (n : ℚ) + Nat.card (Quot (faceSuccessor r).SameCycle) =
      Nat.card G.edgeSet + (2 : ℚ) := by exact_mod_cast h
  simp only [curvature, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    Finset.sum_fiberwise, sum_face_contributions, hand]
  linarith

section
variable {α : Type*} [Fintype α]
open Classical
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/opg-what-is-the-largest-graph-of-positive-curvature.R2.H4.R1.H3.lean (via LTS Wiki)
lemma exists_pos_pow_eq_of_sameCycle {π : Equiv.Perm α} {a b : α}
    (h : π.SameCycle a b) : ∃ k : ℕ, 0 < k ∧ (π ^ k) a = b := by
  obtain ⟨z, rfl⟩ := h
  have hord : 0 < orderOf π := orderOf_pos π
  let m : ℕ := Int.toNat (z % (orderOf π : ℤ) + (orderOf π : ℤ))
  have hm_pos : 0 < m := by
    have h0 : 0 ≤ z % (orderOf π : ℤ) := Int.emod_nonneg z (by omega)
    dsimp only [m]; omega
  refine ⟨m, hm_pos, ?_⟩
  have hcast : (m : ℤ) = z % (orderOf π : ℤ) + (orderOf π : ℤ) := by
    dsimp only [m]
    have h0 : 0 ≤ z % (orderOf π : ℤ) := Int.emod_nonneg z (by omega)
    omega
  rw [← zpow_natCast, hcast, zpow_add, zpow_natCast, pow_orderOf_eq_one, mul_one]
  have hdiv : z = (orderOf π : ℤ) * (z / (orderOf π : ℤ)) + z % (orderOf π : ℤ) :=
    (Int.mul_ediv_add_emod z (orderOf π : ℤ)).symm
  conv_rhs => rw [hdiv]
  rw [zpow_add, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow, one_mul]

lemma sameCycle_iff_exists_nat_pow {π : Equiv.Perm α} {a b : α} :
    π.SameCycle a b ↔ ∃ k : ℕ, (π ^ k) a = b := by
  constructor
  · intro h
    obtain ⟨k, _, hk⟩ := exists_pos_pow_eq_of_sameCycle h
    exact ⟨k, hk⟩
  · rintro ⟨k, rfl⟩
    exact ⟨(k : ℤ), by rw [zpow_natCast]⟩

noncomputable def orbSize (π : Equiv.Perm α) (a : α) : ℕ :=
  Nat.card {x : α // π.SameCycle a x}

lemma pow_orbSize_eq_self (π : Equiv.Perm α) (a : α) :
    (π ^ orbSize π a) a = a ∧
      ∀ i j, i < orbSize π a → j < orbSize π a → (π ^ i) a = (π ^ j) a → i = j := by
  have hex : ∃ k : ℕ, 0 < k ∧ (π ^ k) a = a :=
    exists_pos_pow_eq_of_sameCycle (Equiv.Perm.SameCycle.refl π a)
  let m := Nat.find hex
  have hm_pos : 0 < m := (Nat.find_spec hex).1
  have hm_eq : (π ^ m) a = a := (Nat.find_spec hex).2
  have hm_min : ∀ k, 0 < k → k < m → (π ^ k) a ≠ a :=
    fun k h1 h2 h => Nat.find_min hex h2 ⟨h1, h⟩
  have hpow_mod : ∀ n : ℕ, (π ^ n) a = (π ^ (n % m)) a := by
    intro n
    have hdiv : n = n % m + m * (n / m) := by
      have := Nat.div_add_mod n m
      omega
    have hmul : ∀ q : ℕ, (π ^ (m * q)) a = a := by
      intro q
      induction q with
      | zero => simp
      | succ q ih =>
        rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hm_eq, ih]
    conv_lhs => rw [hdiv, pow_add, Equiv.Perm.mul_apply, hmul (n / m)]
  have hinj : ∀ i j, i < m → j < m → (π ^ i) a = (π ^ j) a → i = j := by
    intro i j hi hj hij
    by_contra hne
    wlog hlt : i < j generalizing i j
    · exact this j i hj hi hij.symm (Ne.symm hne) (by omega)
    have hdiff : (π ^ (j - i)) a = a := by
      apply (π ^ i).injective
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' (by omega), hij]
    exact hm_min (j - i) (by omega) (by omega) hdiff
  let e : Fin m ≃ {x : α // π.SameCycle a x} :=
    { toFun := fun i => ⟨(π ^ i.val) a, sameCycle_iff_exists_nat_pow.mpr ⟨i.val, rfl⟩⟩
      invFun := fun x =>
        let h := sameCycle_iff_exists_nat_pow.mp x.2
        ⟨(Classical.choose h) % m, Nat.mod_lt _ hm_pos⟩
      left_inv := by
        intro i
        ext
        dsimp only
        have hex_i : ∃ k : ℕ, (π ^ k) a = (π ^ i.val) a :=
          sameCycle_iff_exists_nat_pow.mp (sameCycle_iff_exists_nat_pow.mpr ⟨i.val, rfl⟩)
        have hk : (π ^ Classical.choose hex_i) a = (π ^ i.val) a := Classical.choose_spec hex_i
        rw [hpow_mod] at hk
        exact hinj (Classical.choose hex_i % m) i.val (Nat.mod_lt _ hm_pos) i.isLt hk
      right_inv := by
        rintro ⟨x, hx⟩
        ext
        dsimp only
        rw [← hpow_mod]
        exact Classical.choose_spec (sameCycle_iff_exists_nat_pow.mp hx) }
  have hcard : orbSize π a = m := by
    unfold orbSize
    rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [hcard]
  exact ⟨hm_eq, hinj⟩

end

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/opg-what-is-the-largest-graph-of-positive-curvature.R2.H1.lean (via LTS Wiki)
variable {n : ℕ} {G : SimpleGraph (Fin n)}

def dartsAt (G : SimpleGraph (Fin n)) (v : Fin n) :
    {d : G.Dart // d.fst = v} ≃ G.neighborSet v where
  toFun := fun ⟨d, hd⟩ => ⟨d.snd, by change G.Adj v _; rw [← hd]; exact d.adj⟩
  invFun w := ⟨⟨(v,w.val),w.property⟩, rfl⟩
  left_inv := by
    rintro ⟨d, hd⟩
    apply Subtype.ext
    apply SimpleGraph.Dart.ext
    exact Prod.ext hd.symm rfl
  right_inv := fun _ => rfl

structure Map (G : SimpleGraph (Fin n)) where
  hp : IsPCC G
  r : Equiv.Perm G.Dart
  hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst
  he : n + Nat.card (Quot (faceSuccessor r).SameCycle) = Nat.card G.edgeSet + 2
  hf : ∀ d, 3 ≤ faceSize r d
  hk : ∀ v, 0 < curvature r v

namespace Map
variable (M : Map G)

def p := faceSuccessor M.r
noncomputable def f := faceSize M.r
noncomputable def k := curvature M.r
noncomputable def deg (_M : Map G) (v : Fin n) := Nat.card (G.neighborSet v)

lemma dmin (v : Fin n) : 3 ≤ M.deg v := M.hp.2.1 v
lemma kpos (v : Fin n) : 0 < M.k v := M.hk v
lemma gb : ∑ v, M.k v = 2 := gaussBonnet G M.r M.he
lemma fmin (d : G.Dart) : 3 ≤ M.f d := M.hf d
lemma rfst (d : G.Dart) : (M.r d).fst = d.fst :=
  (M.hr _ _).mp (Equiv.Perm.SameCycle.apply_left (Equiv.Perm.SameCycle.refl M.r d))
lemma pfst (d : G.Dart) : (M.p d).fst = d.snd := M.rfst d.symm
lemma fp (d : G.Dart) : M.f (M.p d) = M.f d := by
  have h := Equiv.Perm.SameCycle.apply_left (Equiv.Perm.SameCycle.refl M.p d)
  exact Nat.card_congr (Equiv.subtypeEquivRight (fun _ =>
    ⟨fun hx => h.symm.trans hx, fun hx => h.trans hx⟩) :
    {e // M.p.SameCycle (M.p d) e} ≃ {e // M.p.SameCycle d e})

lemma pper (d : G.Dart) : (M.p ^ M.f d) d = d := by
  classical
  exact (pow_orbSize_eq_self M.p d).1
lemma pinj (d : G.Dart) {i j : ℕ} (hi : i < M.f d) (hj : j < M.f d)
    (h : (M.p ^ i) d = (M.p ^ j) d) : i = j := by
  classical
  exact (pow_orbSize_eq_self M.p d).2 i j hi hj h

lemma deg_eq (d : G.Dart) [DecidableRel G.Adj] : M.deg d.fst = orbSize M.r d :=
  Nat.card_congr ((dartsAt G d.fst).symm.trans
    (Equiv.subtypeEquivRight (fun e => eq_comm.trans (M.hr d e).symm)))

lemma rper (d : G.Dart) : (M.r ^ M.deg d.fst) d = d := by
  classical
  rw [M.deg_eq]
  exact (pow_orbSize_eq_self M.r d).1

lemma rinj (d : G.Dart) {i j : ℕ} (hi : i < M.deg d.fst) (hj : j < M.deg d.fst)
    (h : (M.r ^ i) d = (M.r ^ j) d) : i = j := by
  classical
  rw [M.deg_eq] at hi hj
  exact (pow_orbSize_eq_self M.r d).2 i j hi hj h

lemma atVertex (M : Map G) (v : Fin n) : ∃ d : G.Dart, d.fst = v := by
  have h : 0 < Nat.card (G.neighborSet v) := lt_of_lt_of_le (by decide : 0 < 3) (M.dmin v)
  obtain ⟨x⟩ := (Nat.card_pos_iff.mp h).1
  exact ⟨((dartsAt G v).symm x).val, ((dartsAt G v).symm x).property⟩

lemma rpowfst (d : G.Dart) (i : ℕ) : ((M.r ^ i) d).fst = d.fst :=
  (M.hr d _).mp (by exact ⟨(i : ℤ), by rw [zpow_natCast]⟩) |>.symm

lemma rot {d e : G.Dart} (h : d.fst = e.fst) :
    ∃ i : ℕ, i < M.deg d.fst ∧ (M.r ^ i) d = e := by
  classical
  obtain ⟨i, rfl⟩ := sameCycle_iff_exists_nat_pow.mp ((M.hr d e).mpr h)
  refine ⟨i % M.deg d.fst, Nat.mod_lt _ (by have := M.dmin d.fst; omega), ?_⟩
  have hh (q : ℕ) : (M.r ^ (M.deg d.fst * q)) d = d := by
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, M.rper, ih]
  conv_rhs => rw [← Nat.mod_add_div i (M.deg d.fst), pow_add, Equiv.Perm.mul_apply, hh]

lemma sumAt [DecidableRel G.Adj] (u : G.Dart → ℚ) (d : G.Dart) :
    ∑ e ∈ Finset.univ.filter (fun e : G.Dart => e.fst = d.fst), u e =
      ∑ i ∈ Finset.range (M.deg d.fst), u ((M.r ^ i) d) := by
  symm
  refine Finset.sum_bij (fun i _ => (M.r ^ i) d) ?_ ?_ ?_ (fun _ _ => rfl)
  · exact fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, M.rpowfst d i⟩
  · exact fun _ hi _ hj => M.rinj d (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)
  · intro e he
    obtain ⟨i, hi, h⟩ := M.rot (Finset.mem_filter.mp he).2.symm
    exact ⟨i, Finset.mem_range.mpr hi, h⟩

lemma kform (d : G.Dart) :
    M.k d.fst = 1 - (M.deg d.fst : ℚ) / 2 +
      ∑ i ∈ Finset.range (M.deg d.fst), (M.f ((M.r ^ i) d) : ℚ)⁻¹ := by
  classical
  rw [← M.sumAt (fun e => (M.f e : ℚ)⁻¹)]
  rfl

lemma dmax (v : Fin n) : M.deg v ≤ 5 := by
  obtain ⟨d, rfl⟩ := M.atVertex v
  have hk := M.kpos d.fst
  rw [M.kform] at hk
  have h : ∑ i ∈ Finset.range (M.deg d.fst), (M.f ((M.r ^ i) d) : ℚ)⁻¹ ≤
      ∑ _i ∈ Finset.range (M.deg d.fst), (3 : ℚ)⁻¹ := by
    apply Finset.sum_le_sum
    intro i _
    apply (inv_anti₀ (by norm_num : (0 : ℚ) < 3))
    exact_mod_cast M.fmin _
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
  have hh : (M.deg d.fst : ℚ) < 6 := by linarith
  exact Nat.le_of_lt_succ (by exact_mod_cast hh)

lemma sumrot [DecidableRel G.Adj] (u : G.Dart → ℚ) (w : Fin n → ℚ)
    (h : ∀ d : G.Dart, w d.fst ≤ ∑ i ∈ Finset.range (M.deg d.fst), u ((M.r ^ i) d)) :
    ∑ v, w v ≤ ∑ d, u d := by
  rw [← Finset.sum_fiberwise Finset.univ (fun d : G.Dart => d.fst)]
  apply Finset.sum_le_sum
  intro v _
  obtain ⟨d,rfl⟩ := M.atVertex v
  rw [M.sumAt]
  exact h d
end Map

namespace Map

variable {n : ℕ} {G : SimpleGraph (Fin n)} (M : Map G)

-- If two large face boundaries are joined in the pattern below, the
-- local restrictions propagate around both boundaries. Connectedness then
-- forces the whole graph to be a prism or an antiprism.
section Rings

variable {m : ℕ}

def strand (A B : Fin m → Fin n) (u : Fin m × Fin 2) : Fin n :=
  if u.2 = 0 then A u.1 else B u.1

def slot (u : Fin m × Fin 2) : Fin (2 * m) :=
  ⟨2 * u.1.val + u.2.val, by omega⟩

lemma slotBij : Function.Bijective (slot (m := m)) := by
  constructor
  · rintro ⟨i,a⟩ ⟨j,b⟩ h
    have e : 2 * i.val + a.val = 2 * j.val + b.val := congrArg Fin.val h
    exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
  · intro i
    refine ⟨(⟨i.val / 2, by omega⟩, ⟨i.val % 2, by omega⟩), Fin.ext ?_⟩
    dsimp [slot]
    omega

lemma diffFin {l : ℕ} (i j : Fin l) :
    ((i - j).val : ℤ) = i.val - (j.val : ℤ) + if j.val ≤ i.val then 0 else (l : ℤ) := by
  have h := Fin.intCast_val_sub_eq_sub_add_ite i j
  change ((i - j).val : ℤ) = i.val - (j.val : ℤ) + if j ≤ i then 0 else (l : ℤ)
  split_ifs at h ⊢ <;> omega

variable [NeZero m]

lemma stepFin (hm : 3 ≤ m) (i j : Fin m) :
    j = i + 1 ↔ (j - i).val = 1 := by
  rw [← sub_eq_iff_eq_add', Fin.ext_iff, Fin.val_one', Nat.mod_eq_of_lt (by omega)]

lemma prevFin (hm : 3 ≤ m) (i j : Fin m) :
    j = i - 1 ↔ (i - j).val = 1 := by
  rw [eq_sub_iff_add_eq, eq_comm, stepFin hm]

lemma slotSame (hm : 3 ≤ m) (i j : Fin m) (a : Fin 2) :
    (antiprismGraph m).Adj (slot (i,a)) (slot (j,a)) ↔ j = i + 1 ∨ j = i - 1 := by
  rw [antiprismGraph, SimpleGraph.fromRel_adj, stepFin hm, prevFin hm,
    ne_eq, slotBij.1.eq_iff]
  simp only [Prod.mk.injEq, and_true]
  have h := diffFin (slot (i,a)) (slot (j,a))
  have h' := diffFin (slot (j,a)) (slot (i,a))
  have e := diffFin i j
  have e' := diffFin j i
  simp only [slot] at h h' ⊢
  split_ifs at h h' e e' <;> omega

lemma slotAcross (hm : 3 ≤ m) (i j : Fin m) :
    (antiprismGraph m).Adj (slot (i,0)) (slot (j,1)) ↔ j = i ∨ j = i - 1 := by
  rw [antiprismGraph, SimpleGraph.fromRel_adj, prevFin hm, ne_eq, slotBij.1.eq_iff]
  simp only [Prod.mk.injEq, zero_ne_one, and_false, not_false_eq_true, true_and]
  have h := diffFin (slot (i,0)) (slot (j,1))
  have h' := diffFin (slot (j,1)) (slot (i,0))
  have e := diffFin i j
  simp only [slot, Fin.val_zero, Fin.val_one] at h h' ⊢
  split_ifs at h h' e <;> omega

lemma ringsAbsurd (hp : IsPCC G) (hm : 3 ≤ m) (t : ℕ) (A B : Fin m → Fin n)
    (ha : Function.Injective A) (hb : Function.Injective B) (hx : ∀ i j, A i ≠ B j)
    (h0 : ∀ i u, G.Adj (A i) u ↔ u = A (i + 1) ∨ u = A (i - 1) ∨
      u = B i ∨ (t = 3 ∧ u = B (i - 1)))
    (h1 : ∀ i u, G.Adj (B i) u ↔ u = B (i - 1) ∨ u = B (i + 1) ∨
      u = A i ∨ (t = 3 ∧ u = A (i + 1))) : False := by
  have hy : ∀ i j, B i ≠ A j := fun i j => (hx j i).symm
  have cov : ∀ v, (∃ i, A i = v) ∨ (∃ i, B i = v) := by
    intro v
    have w := (SimpleGraph.reachable_iff_reflTransGen _ _).mp (hp.1.preconnected (A 0) v)
    induction w with
    | refl => exact Or.inl ⟨0,rfl⟩
    | tail _ hh ih =>
      rcases ih with ⟨i,rfl⟩ | ⟨i,rfl⟩
      · rcases (h0 i _).1 hh with rfl | rfl | rfl | ⟨_,rfl⟩
        · exact Or.inl ⟨_,rfl⟩
        · exact Or.inl ⟨_,rfl⟩
        · exact Or.inr ⟨_,rfl⟩
        · exact Or.inr ⟨_,rfl⟩
      · rcases (h1 i _).1 hh with rfl | rfl | rfl | ⟨_,rfl⟩
        · exact Or.inr ⟨_,rfl⟩
        · exact Or.inr ⟨_,rfl⟩
        · exact Or.inl ⟨_,rfl⟩
        · exact Or.inl ⟨_,rfl⟩
  have bij : Function.Bijective (strand A B) := by
    constructor
    · rintro ⟨i,a⟩ ⟨j,b⟩
      fin_cases a <;> fin_cases b <;> simp [strand, hx, hy, ha.eq_iff, hb.eq_iff]
    · intro v
      rcases cov v with ⟨i,h⟩ | ⟨i,h⟩
      · exact ⟨(i,0),h⟩
      · exact ⟨(i,1),h⟩
  let e := Equiv.ofBijective (strand A B) bij
  by_cases ht : t = 3
  · have adj : ∀ i j : Fin m × Fin 2,
        G.Adj (e i) (e j) ↔ (antiprismGraph m).Adj (slot i) (slot j) := by
      rintro ⟨i,a⟩ ⟨j,b⟩
      have ba : (antiprismGraph m).Adj (slot (i,1)) (slot (j,0)) ↔ i = j ∨ i = j - 1 := by
        rw [SimpleGraph.adj_comm, slotAcross hm]
      fin_cases a <;> fin_cases b
      · change G.Adj (A i) (A j) ↔ (antiprismGraph m).Adj (slot (i,0)) (slot (j,0))
        simp [h0, slotSame hm, ha.eq_iff, hx]
      · change G.Adj (A i) (B j) ↔ (antiprismGraph m).Adj (slot (i,0)) (slot (j,1))
        simp [h0, slotAcross hm, hb.eq_iff, hy, ht]
      · change G.Adj (B i) (A j) ↔ (antiprismGraph m).Adj (slot (i,1)) (slot (j,0))
        simp only [ba, h1, hx, ha.eq_iff, ht, true_and, false_or, eq_sub_iff_add_eq]
        grind
      · change G.Adj (B i) (B j) ↔ (antiprismGraph m).Adj (slot (i,1)) (slot (j,1))
        simp [h1, slotSame hm, hb.eq_iff, hy, or_comm]
    apply (hp.2.2.1 m hm).2
    refine ⟨⟨e.symm.trans (Equiv.ofBijective slot slotBij), ?_⟩⟩
    intro u v
    change (antiprismGraph m).Adj (slot (e.symm u)) (slot (e.symm v)) ↔ G.Adj u v
    rw [← adj, e.apply_symm_apply, e.apply_symm_apply]
  · apply (hp.2.2.1 m hm).1
    refine ⟨SimpleGraph.Iso.symm (G := (SimpleGraph.cycleGraph m).boxProd
      (⊤ : SimpleGraph (Fin 2))) (G' := G) ⟨e,?_⟩⟩
    rintro ⟨i,a⟩ ⟨j,b⟩
    rw [SimpleGraph.boxProd_adj, SimpleGraph.cycleGraph_adj', SimpleGraph.top_adj]
    fin_cases a <;> fin_cases b <;>
      simp [e, Equiv.ofBijective_apply, strand, h0, h1, hx, hy, ht, ha.eq_iff, hb.eq_iff,
        stepFin hm, prevFin hm, or_comm, eq_comm]

end Rings

lemma sideUp {a b : ℕ} (hb : 0 < b) (h : b ≤ a) : (a : ℚ)⁻¹ ≤ (b : ℚ)⁻¹ := by
  rw [← one_div, ← one_div]
  exact one_div_le_one_div_of_le (by exact_mod_cast hb) (by exact_mod_cast h)

lemma trimTriple {a b : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b)
    (h : 1/2 < (42 : ℚ)⁻¹ + (a : ℚ)⁻¹ + (b : ℚ)⁻¹) :
    (a = 3 ∧ b ≤ 6) ∨ (a = 4 ∧ b = 4) ∨ (a ≤ 6 ∧ b = 3) := by
  have l : a ≤ 6 := by
    by_contra! l
    linarith [sideUp (by decide) (show 7 ≤ a by omega), sideUp (by decide) hb]
  have r : b ≤ 6 := by
    by_contra! r
    linarith [sideUp (by decide) (show 7 ≤ b by omega), sideUp (by decide) ha]
  by_cases h1 : a = 3
  · exact Or.inl ⟨h1,r⟩
  by_cases h2 : b = 3
  · exact Or.inr (Or.inr ⟨l,h2⟩)
  have h3 : a ≤ 4 := by
    by_contra! h3
    linarith [sideUp (by decide) (show 5 ≤ a by omega), sideUp (by decide) (show 4 ≤ b by omega)]
  have h4 : b ≤ 4 := by
    by_contra! h4
    linarith [sideUp (by decide) (show 5 ≤ b by omega), sideUp (by decide) (show 4 ≤ a by omega)]
  omega

lemma rim3 {d : G.Dart} (hd : M.deg d.fst = 3) :
    M.r (M.r (M.r d)) = d := by
  have h := M.rper d
  rw [hd] at h
  simpa [pow_succ', Equiv.Perm.mul_apply] using h

lemma rim4 {d : G.Dart} (hd : M.deg d.fst = 4) :
    M.r (M.r (M.r (M.r d))) = d := by
  have h := M.rper d
  rw [hd] at h
  simpa [pow_succ', Equiv.Perm.mul_apply] using h

lemma rim5 {d : G.Dart} (hd : M.deg d.fst = 5) :
    M.r (M.r (M.r (M.r (M.r d)))) = d := by
  have h := M.rper d
  rw [hd] at h
  simpa [pow_succ', Equiv.Perm.mul_apply] using h

def Huge (d : G.Dart) : Prop := 42 ≤ M.f d

lemma hugeCases {d : G.Dart} (hd : M.Huge d) :
    (M.deg d.fst = 3 ∧
     ((M.f (M.r d) = 3 ∧ M.f (M.r (M.r d)) ≤ 6) ∨
      (M.f (M.r d) = 4 ∧ M.f (M.r (M.r d)) = 4) ∨
      (M.f (M.r d) ≤ 6 ∧ M.f (M.r (M.r d)) = 3))) ∨
    (M.deg d.fst = 4 ∧ M.f (M.r d) = 3 ∧ M.f (M.r (M.r d)) = 3 ∧
      M.f (M.r (M.r (M.r d))) = 3) := by
  have k := M.kpos d.fst
  rw [M.kform d] at k
  have l := M.dmin d.fst
  have u := M.dmax d.fst
  have a := M.fmin (M.r d)
  have b := M.fmin (M.r (M.r d))
  have c := M.fmin (M.r (M.r (M.r d)))
  have p := sideUp (by decide) (show 42 ≤ M.f d from hd)
  have pa := sideUp (by decide) a
  have pb := sideUp (by decide) b
  have pc := sideUp (by decide) c
  rcases (show M.deg d.fst = 3 ∨ M.deg d.fst = 4 ∨ M.deg d.fst = 5 by omega) with h|h|h <;>
    simp [h, Finset.sum_range_succ, pow_succ', Equiv.Perm.mul_apply] at k
  · exact Or.inl ⟨h, trimTriple a b (by linarith)⟩
  · refine Or.inr ⟨h, ?_, ?_, ?_⟩
    · by_contra ne
      linarith [sideUp (by decide) (show 4 ≤ M.f (M.r d) by omega)]
    · by_contra ne
      linarith [sideUp (by decide) (show 4 ≤ M.f (M.r (M.r d)) by omega)]
    · by_contra ne
      linarith [sideUp (by decide) (show 4 ≤ M.f (M.r (M.r (M.r d))) by omega)]
  · exfalso
    linarith [sideUp (by decide) (M.fmin (M.r (M.r (M.r (M.r d)))))]

lemma hugeUnique {x y : G.Dart} (hx : M.Huge x) (hy : M.Huge y)
    (h : x.fst = y.fst) : x = y := by
  obtain ⟨i,hi,rfl⟩ := M.rot h
  unfold Huge at hy
  rcases M.hugeCases hx with ⟨e,w⟩ | ⟨e,a,b,c⟩ <;> rw [e] at hi <;>
    interval_cases i <;> simp [pow_succ', Equiv.Perm.mul_apply] at hy ⊢ <;> omega

lemma hugeP {d : G.Dart} (h : M.Huge d) : M.Huge (M.p d) := by
  unfold Huge
  rw [M.fp]
  exact h

lemma bigBack (d : G.Dart) : M.p.symm d = (M.r.symm d).symm := by
  apply M.p.injective
  rw [Equiv.apply_symm_apply]
  change d = M.r ((M.r.symm d).symm.symm)
  simp

lemma hugeBack {d : G.Dart} (h : M.Huge d) : M.Huge (M.p.symm d) := by
  unfold Huge
  rw [← M.fp, Equiv.apply_symm_apply]
  exact h

lemma bigSide (d : G.Dart) : M.f d.symm = M.f (M.r d) := by
  rw [← M.fp]
  change M.f (M.r d.symm.symm) = _
  rw [SimpleGraph.Dart.symm_symm]

lemma bigNo2 {d : G.Dart} (hd : M.Huge d) : ¬ M.Huge (M.r.symm (M.r.symm d)) := by
  intro he
  have h : M.r.symm (M.r.symm d) = d := by
    apply M.hugeUnique he hd
    have e (a : G.Dart) : (M.r.symm a).fst = a.fst := by
      simpa only [Equiv.apply_symm_apply] using (M.rfst (M.r.symm a)).symm
    rw [e, e]
  have t : (M.r ^ (2:ℕ)) d = (M.r ^ (0:ℕ)) d := by
    have q := congrArg (fun a => M.r (M.r a)) h
    simpa [pow_two, Equiv.Perm.mul_apply] using q.symm
  have q := M.rinj d (i := 2) (j := 0) (M.dmin _) (by have := M.dmin d.fst; omega) t
  omega

lemma bigTri {d : G.Dart} (h : M.f d = 3) : M.p (M.p (M.p d)) = d := by
  have t := M.pper d
  rw [h] at t
  simpa [pow_succ', Equiv.Perm.mul_apply] using t

lemma bigQuad {d : G.Dart} (h : M.f d = 4) : M.p (M.p (M.p (M.p d))) = d := by
  have t := M.pper d
  rw [h] at t
  simpa [pow_succ', Equiv.Perm.mul_apply] using t

lemma bigPd (d : G.Dart) : M.p d.symm = M.r d := by
  change M.r d.symm.symm = _
  rw [SimpleGraph.Dart.symm_symm]

lemma bigRev (d : G.Dart) : M.r.symm (M.p d) = d.symm :=
  M.r.symm_apply_apply d.symm

lemma bigThin {x y : G.Dart} (hx : M.Huge x) (hy : M.Huge y)
    (ht : M.f (M.r x) = 3) (he : (M.r x).symm = M.r.symm (M.r.symm y)) : False := by
  have t := M.bigTri (d := x.symm) ((M.bigSide x).trans ht)
  rw [M.bigPd] at t
  have w : M.p (M.r x) = M.r.symm y := by
    change M.r ((M.r x).symm) = _
    rw [he, Equiv.apply_symm_apply]
  rw [w, ← M.bigRev x] at t
  have u := congrArg M.r.symm t
  change M.r.symm (M.p (M.r.symm y)) = M.r.symm (M.r.symm (M.p x)) at u
  rw [M.bigRev, ← M.bigBack] at u
  exact M.bigNo2 (M.hugeP hx) (u ▸ M.hugeBack hy)

lemma revBig {x y : G.Dart} (e : x.symm = y) : y.symm = x := by
  rw [← e, SimpleGraph.Dart.symm_symm]

lemma rev2Big {x : G.Dart} (h : M.deg x.fst = 3) :
    M.r.symm (M.r.symm x) = M.r x := by
  apply M.r.injective
  rw [Equiv.apply_symm_apply]
  apply M.r.injective
  rw [Equiv.apply_symm_apply, M.rim3 h]

lemma rev3Big {x : G.Dart} (h : M.deg x.fst = 4) :
    M.r.symm (M.r.symm x) = M.r (M.r x) := by
  apply M.r.injective
  rw [Equiv.apply_symm_apply]
  apply M.r.injective
  rw [Equiv.apply_symm_apply, M.rim4 h]

lemma revOneBig {x : G.Dart} (h : M.deg x.fst = 3) :
    M.r.symm x = M.r (M.r x) := by
  apply M.r.injective
  rw [Equiv.apply_symm_apply, M.rim3 h]

lemma bigTurn (y : G.Dart) : M.p (M.r.symm y) = M.r (M.p.symm y) := by
  rw [M.bigBack]
  rfl

lemma backTri {y : G.Dart} (h : M.f (M.r.symm y) = 3) :
    (M.r (M.p.symm y)).symm = M.r.symm ((M.r.symm (M.r.symm y)).symm) := by
  have e := M.bigTri h
  rw [M.bigTurn] at e
  have q := congrArg M.r.symm e
  rw [M.bigRev] at q
  have t := congrArg M.r.symm (revBig q)
  rw [M.bigRev] at t
  exact t.symm

def Weld (x y : G.Dart) : Prop :=
  M.Huge x ∧ M.Huge y ∧ (M.r x).symm = M.r y

lemma weldSwap {x y : G.Dart} (h : M.Weld x y) : M.Weld y x :=
  ⟨h.2.1, h.1, revBig h.2.2⟩

lemma weldType {x y : G.Dart} (h : M.Weld x y) :
    (M.deg x.fst = 4 ∧ M.deg y.fst = 4 ∧ M.f (M.r x) = 3 ∧ M.f (M.r y) = 3) ∨
    (M.deg x.fst = 3 ∧ M.deg y.fst = 3 ∧ M.f (M.r x) = 4 ∧ M.f (M.r y) = 4) := by
  have q : M.f (M.r (M.r x)) = M.f (M.r y) := (M.bigSide (M.r x)).symm.trans
    (congrArg M.f h.2.2)
  have q' : M.f (M.r (M.r y)) = M.f (M.r x) := (M.bigSide (M.r y)).symm.trans
    (congrArg M.f (revBig h.2.2))
  have u : M.deg y.fst ≠ 3 ∨ M.f (M.r x) ≠ 3 := by
    by_contra! a
    exact M.bigThin h.1 h.2.1 a.2 (h.2.2.trans (M.rev2Big a.1).symm)
  have v : M.deg x.fst ≠ 3 ∨ M.f (M.r y) ≠ 3 := by
    by_contra! a
    exact M.bigThin h.2.1 h.1 a.2 ((revBig h.2.2).trans (M.rev2Big a.1).symm)
  have a := M.hugeCases h.1
  have b := M.hugeCases h.2.1
  omega

lemma weldEdge {x y : G.Dart} (h : M.Weld x y) (p : M.f (M.r x) = 3) :
    (M.r (M.r y)).symm = M.r.symm (M.r.symm (M.p x)) := by
  have e := M.bigTri (d := x.symm) ((M.bigSide x).trans p)
  rw [M.bigPd] at e
  have t : M.p (M.r x) = M.r (M.r y) := congrArg M.r h.2.2
  rw [t] at e
  rw [M.bigRev, ← e, M.bigRev]

lemma weldProp {x y : G.Dart} (h : M.Weld x y) :
    M.Weld (M.p x) (M.p.symm y) ∧ M.f (M.r (M.p x)) = M.f (M.r x) := by
  have u := M.hugeP h.1
  have v := M.hugeBack h.2.1
  rcases M.weldType h with ⟨_,dy,t,_⟩ | ⟨_,dy,t,_⟩
  · have e := M.weldEdge h t
    have b := M.hugeCases h.2.1
    have z := M.hugeCases u
    have hy : M.f (M.r (M.r (M.r y))) = 3 := by omega
    have hx : M.f (M.r.symm (M.r.symm (M.p x))) = 3 := by
      rw [← e, M.bigSide, hy]
    have d : M.deg (M.p x).fst = 4 := by
      rcases z with ⟨d,_⟩|⟨d,_⟩
      · rw [M.rev2Big d] at hx e
        exact (M.bigThin u h.2.1 hx ((revBig e).trans (M.rev3Big dy).symm)).elim
      · exact d
    have f : M.f (M.r.symm y) = 3 := by
      have a := congrArg M.r (M.rev3Big dy)
      rw [Equiv.apply_symm_apply] at a
      rw [a,hy]
    have l := M.backTri f
    rw [M.rev3Big dy, e, M.rev3Big d, Equiv.symm_apply_apply] at l
    exact ⟨⟨u,v,revBig l⟩, by omega⟩
  · have e := M.bigQuad (d := x.symm) ((M.bigSide x).trans t)
    have w : M.p (M.r x) = M.r (M.r y) := congrArg M.r h.2.2
    rw [M.bigPd, w, ← M.revOneBig dy, M.bigTurn] at e
    have l : (M.r (M.p.symm y)).symm = M.r.symm (M.r.symm (M.p x)) := by
      rw [M.bigRev, ← e, M.bigRev]
    have q : M.f (M.r.symm (M.p x)) = 4 := by rw [M.bigRev, M.bigSide, t]
    have d : M.deg (M.p x).fst = 3 := by
      rcases M.hugeCases u with ⟨d,_⟩|⟨d,_,_,hh⟩
      · exact d
      · have a := congrArg M.r (M.rev3Big d)
        rw [Equiv.apply_symm_apply] at a
        rw [a,hh] at q
        omega
    rw [M.rev2Big d] at l
    have result : M.Weld (M.p x) (M.p.symm y) := ⟨u,v,revBig l⟩
    have z := M.weldType result
    exact ⟨result, by omega⟩

def joinRim (x : G.Dart) : G.Dart := M.r.symm ((M.r x).symm)

lemma joinEq {x y : G.Dart} (h : M.Weld x y) : M.joinRim x = y := by
  unfold joinRim
  rw [h.2.2, Equiv.symm_apply_apply]

lemma joinOnce {x y : G.Dart} (h : M.Weld x y) : (M.r x).snd = y.fst := by
  change (M.r x).symm.fst = _
  rw [h.2.2, M.rfst]

lemma joinDiag {x y : G.Dart} (h : M.Weld x y) (t : M.f (M.r x) = 3) :
    (M.r (M.r x)).snd = (M.p y).fst := by
  have q := M.weldType h
  have t' : M.f (M.r y) = 3 := by omega
  change (M.r (M.r x)).symm.fst = _
  have e (d : G.Dart) : (M.r.symm d).fst = d.fst := by
    simpa only [Equiv.apply_symm_apply] using (M.rfst (M.r.symm d)).symm
  rw [M.weldEdge (M.weldSwap h) t', e, e]

lemma joinNeighbors {x y : G.Dart} (h : M.Weld x y) (v : Fin n) :
    G.Adj x.fst v ↔ v = (M.p x).fst ∨ v = (M.p.symm x).fst ∨ v = y.fst ∨
      (M.f (M.r x) = 3 ∧ v = (M.p y).fst) := by
  have e : (M.p.symm x).fst = (M.r.symm x).snd := by rw [M.bigBack]; rfl
  rw [e, M.pfst, ← M.joinOnce h]
  constructor
  · intro a
    let d : G.Dart := ⟨(x.fst,v),a⟩
    obtain ⟨i,hi,q⟩ := M.rot (show x.fst = d.fst from rfl)
    have z : v = ((M.r ^ i) x).snd := by rw [q]
    rcases M.weldType h with ⟨dx,_,t,_⟩|⟨dx,_,_,_⟩
    · have u := congrArg M.r (M.rev3Big dx)
      rw [Equiv.apply_symm_apply] at u
      rw [u, ← M.joinDiag h t]
      rw [dx] at hi
      interval_cases i <;> simp [pow_succ', Equiv.Perm.mul_apply] at z <;> grind
    · rw [M.revOneBig dx]
      rw [dx] at hi
      interval_cases i <;> simp [pow_succ', Equiv.Perm.mul_apply] at z <;> grind
  · rintro (rfl|rfl|rfl|⟨t,rfl⟩)
    · exact x.adj
    · have a := (M.r.symm x).adj
      have w : (M.r.symm x).fst = x.fst := by
        simpa only [Equiv.apply_symm_apply] using (M.rfst (M.r.symm x)).symm
      rwa [w] at a
    · simpa only [M.rfst] using (M.r x).adj
    · rw [← M.joinDiag h t]
      simpa only [M.rfst] using (M.r (M.r x)).adj

lemma joinSep (j : ℕ) {x y : G.Dart} (h : M.Weld x y) :
    (M.p ^ j) x ≠ y := by
  match j with
  | 0 =>
    simp only [pow_zero, Equiv.Perm.one_apply]
    intro e
    exact (M.r x).symm_ne (h.2.2.trans (congrArg M.r e.symm))
  | 1 =>
    simp only [pow_one]
    intro e
    have a := M.joinOnce h
    rw [← e, M.pfst] at a
    have b : M.r x = x := SimpleGraph.Dart.ext _ _ (Prod.ext (M.rfst x) a)
    have d := M.dmin x.fst
    have u := M.rinj x (i := 1) (j := 0) (by omega) (by omega) (by simpa using b)
    omega
  | j + 2 =>
    intro e
    apply joinSep j (M.weldProp h).1
    apply M.p.injective
    rw [Equiv.apply_symm_apply, ← e]
    rw [pow_succ', Equiv.Perm.mul_apply, pow_succ, Equiv.Perm.mul_apply]
termination_by j

lemma joinRow {x y : G.Dart} (h : M.Weld x y) (i : ℕ) :
    M.Weld ((M.p ^ i) x) (M.joinRim ((M.p ^ i) x)) ∧
      M.f (M.r ((M.p ^ i) x)) = M.f (M.r x) := by
  induction i with
  | zero => simpa [M.joinEq h] using h
  | succ i ih =>
    obtain ⟨q,r⟩ := M.weldProp ih.1
    rw [pow_succ', Equiv.Perm.mul_apply, M.joinEq q]
    exact ⟨q,r.trans ih.2⟩

lemma noWeld {x y : G.Dart} (h : M.Weld x y) : False := by
  let m := M.f x
  have hm : 3 ≤ m := M.fmin x
  let _ : NeZero m := ⟨by omega⟩
  let X (i : Fin m) := (M.p ^ i.val) x
  let Y (i : Fin m) := M.joinRim (X i)
  have w (i : Fin m) : M.Weld (X i) (Y i) := (M.joinRow h i.val).1
  have f (i : Fin m) : M.f (M.r (X i)) = M.f (M.r x) := (M.joinRow h i.val).2
  have g (i : Fin m) : M.f (M.r (Y i)) = M.f (M.r x) := by
    have q := M.weldType (w i)
    have a := f i
    omega
  have xs (i : Fin m) : M.p (X i) = X (i+1) := by
    dsimp only [X]
    rw [← Equiv.Perm.mul_apply, ← pow_succ', Fin.val_add_eq_ite, Fin.val_one',
      Nat.mod_eq_of_lt (show 1 < m by omega)]
    split
    · have e : i.val + 1 = m := by omega
      rw [e, Nat.sub_self, pow_zero, Equiv.Perm.one_apply]
      exact M.pper x
    · rfl
  have xb (i : Fin m) : M.p.symm (X i) = X (i-1) := by
    apply M.p.injective
    rw [Equiv.apply_symm_apply, xs, sub_add_cancel]
  have yb (i : Fin m) : M.p.symm (Y i) = Y (i+1) := by
    have a := M.joinEq (M.weldProp (w i)).1
    rw [xs] at a
    exact a.symm
  have ys (i : Fin m) : M.p (Y i) = Y (i-1) := by
    apply M.p.symm.injective
    rw [Equiv.symm_apply_apply, yb, sub_add_cancel]
  have xa : Function.Injective (fun i => (X i).fst) := by
    intro i j e
    exact Fin.ext (M.pinj x i.isLt j.isLt (M.hugeUnique (w i).1 (w j).1 e))
  have ya : Function.Injective (fun i => (Y i).fst) := by
    intro i j e
    have a := M.hugeUnique (w i).2.1 (w j).2.1 e
    apply xa
    change (X i).fst = (X j).fst
    rw [← M.joinEq (M.weldSwap (w i)), a, M.joinEq (M.weldSwap (w j))]
  have sep (i j : Fin m) : (X i).fst ≠ (Y j).fst := by
    intro e
    apply M.joinSep (i.val+m-j.val) (w j)
    have q : (M.p ^ (i.val+m-j.val)) (X j) = X i := by
      dsimp only [X]
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel (by omega),
        pow_add, Equiv.Perm.mul_apply]
      exact congrArg (M.p ^ i.val) (M.pper x)
    rw [q]
    exact M.hugeUnique (w i).1 (w j).2.1 e
  apply ringsAbsurd M.hp hm (M.f (M.r x)) (fun i => (X i).fst) (fun i => (Y i).fst) xa ya sep
  · intro i u
    simpa only [xs, xb, ys, f] using M.joinNeighbors (w i) u
  · intro i u
    simpa only [xs, yb, ys, g] using M.joinNeighbors (M.weldSwap (w i)) u

def OnRim (v : Fin n) : Prop := ∃ x : G.Dart, M.Huge x ∧ x.fst = v

lemma nearInner {d : G.Dart} (h : M.OnRim d.fst) (a : M.f d ≤ 6) (b : M.f d.symm ≤ 6) :
    ∃ x : G.Dart, M.Huge x ∧
      (d = M.r x ∨ (d = M.r (M.r x) ∧ M.deg x.fst = 4)) := by
  obtain ⟨x,hx,e⟩ := h
  refine ⟨x,hx,?_⟩
  obtain ⟨i,hi,rfl⟩ := M.rot e
  rw [M.bigSide] at b
  have s : 42 ≤ M.f x := hx
  rcases M.hugeCases hx with ⟨d3,_⟩|⟨d4,_⟩
  · rw [d3] at hi
    interval_cases i <;> simp [pow_succ', Equiv.Perm.mul_apply, M.rim3 d3] at a b ⊢ <;> omega
  · rw [d4] at hi
    interval_cases i <;> simp [pow_succ', Equiv.Perm.mul_apply, M.rim4 d4, d4] at a b ⊢ <;> omega

lemma innerClash {x y : G.Dart} (hx : M.Huge x) (hy : M.Huge y)
    (e : (M.r x).symm = M.r (M.r y)) (dy : M.deg y.fst = 4) : False := by
  have q := M.hugeCases hy
  have t : M.f (M.r x) = 3 := by
    rw [← revBig e, M.bigSide]
    omega
  exact M.bigThin hx hy t (e.trans (M.rev3Big dy).symm)

lemma noBoth {d : G.Dart} (h : M.OnRim d.fst) (h' : M.OnRim d.symm.fst)
    (a : M.f d ≤ 6) (b : M.f d.symm ≤ 6) : False := by
  obtain ⟨x,hx,e⟩ := M.nearInner h a b
  obtain ⟨y,hy,f⟩ := M.nearInner h' b (by rwa [SimpleGraph.Dart.symm_symm])
  rcases e with rfl|⟨rfl,dx⟩ <;> rcases f with f|⟨f,dy⟩
  · exact M.noWeld ⟨hx,hy,f⟩
  · exact M.innerClash hx hy f dy
  · exact M.innerClash hy hx (revBig f) dx
  · have q := M.hugeCases hx
    have a := congrArg M.r (M.rev3Big dx)
    rw [Equiv.apply_symm_apply] at a
    have t : M.f (M.r.symm x) = 3 := by rw [a]; omega
    have w := M.backTri t
    rw [M.rev3Big dx, f, Equiv.symm_apply_apply] at w
    exact M.noWeld ⟨M.hugeBack hx,hy,w⟩

-- Amounts a vertex away from the large faces can contribute along an edge
-- between an a-gon and a b-gon. The degree cases below bound their sum.
def dues (a b : ℕ) : ℚ :=
  if a = 3 ∧ b = 3 then 1/200
  else if (a = 3 ∧ b = 6) ∨ (a = 6 ∧ b = 3) ∨ (a = 4 ∧ b = 4) then 1/100 else 0

lemma duesBounds (a b : ℕ) : 0 ≤ dues a b ∧ dues a b ≤ 1/100 := by
  unfold dues
  split_ifs <;> norm_num

lemma duesOnly {a b : ℕ} (h : dues a b ≠ 0) :
    (a = 3 ∧ b = 3) ∨ (a = 3 ∧ b = 6) ∨ (a = 6 ∧ b = 3) ∨ (a = 4 ∧ b = 4) := by
  unfold dues at h
  split_ifs at h <;> tauto

lemma duesSym (a b : ℕ) : dues a b = dues b a := by
  unfold dues
  split_ifs <;> first | rfl | omega

lemma duesHigh {a : ℕ} (ha : 7 ≤ a) (b : ℕ) : dues a b = 0 ∧ dues b a = 0 := by
  constructor <;> by_contra h <;> have := duesOnly h <;> omega

lemma dues3 {a b c : ℕ} (h : dues a b ≠ 0) (hc : 3 ≤ c) (uc : c ≤ 41) :
    dues a b + dues b c + dues c a ≤
      1 - (3:ℚ)/2 + ((a : ℚ)⁻¹ + (b : ℚ)⁻¹ + (c : ℚ)⁻¹) := by
  have p : 0 < c := by omega
  have q : dues a b + dues b c + dues c a ≤ 1/100 + 1/100 + 1/100 := by
    exact add_le_add (add_le_add (duesBounds _ _).2 (duesBounds _ _).2) (duesBounds _ _).2
  have r : (1/2:ℚ) ≤ (a:ℚ)⁻¹ + (b:ℚ)⁻¹ := by
    rcases duesOnly h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num
  by_cases u : 7 ≤ c
  · rw [(duesHigh u b).2, (duesHigh u a).1]
    linarith [(duesBounds a b).2, sideUp p uc]
  · linarith [sideUp p (show c ≤ 6 by omega)]

lemma dues4same {c d : ℕ} (hc : 3 ≤ c) (hcd : c ≤ d) (hd : d ≤ 41)
    (k : (1/3:ℚ) < (c:ℚ)⁻¹ + (d:ℚ)⁻¹) :
    dues 3 3 + dues 3 c + dues c d + dues d 3 ≤ (c:ℚ)⁻¹ + (d:ℚ)⁻¹ - 1/3 := by
  have p : 0 < c := by omega
  have q : 0 < d := by omega
  have t := sideUp p hcd
  have z : c ≤ 5 := by
    by_contra! z
    linarith [sideUp (by decide) (show 6 ≤ c by omega)]
  have lo := sideUp q hd
  by_cases l : 7 ≤ d
  · rw [(duesHigh l c).2, (duesHigh l 3).1]
    interval_cases c
    · norm_num [dues]
      linarith
    · have u : d ≤ 11 := by
        by_contra! u
        linarith [sideUp (by decide) (show 12 ≤ d by omega)]
      norm_num [dues]
      linarith [sideUp q u]
    · have u : d ≤ 7 := by
        by_contra! u
        linarith [sideUp (by decide) (show 8 ≤ d by omega)]
      norm_num [dues]
      linarith [sideUp q u]
  · have w := sideUp q (show d ≤ 6 by omega)
    have s := sideUp p z
    have v : dues 3 3 = 1/200 := by norm_num [dues]
    have b : dues 3 c ≤ 1/200 := by
      interval_cases c <;> norm_num [dues]
    linarith [(duesBounds c d).2, (duesBounds d 3).2]

lemma dues4aux {a b c d : ℕ} (h : dues a b ≠ 0) (hc : 3 ≤ c) (hcd : c ≤ d) (hd : d ≤ 41)
    (k : (1:ℚ) < (a:ℚ)⁻¹ + (b:ℚ)⁻¹ + (c:ℚ)⁻¹ + (d:ℚ)⁻¹) :
    dues a b + dues b c + dues c d + dues d a ≤
      (a:ℚ)⁻¹ + (b:ℚ)⁻¹ + (c:ℚ)⁻¹ + (d:ℚ)⁻¹ - 1 := by
  by_cases e : a = 3 ∧ b = 3
  · obtain ⟨rfl,rfl⟩ := e
    linarith [dues4same hc hcd hd (by linarith)]
  have p : (a:ℚ)⁻¹ + (b:ℚ)⁻¹ = 1/2 := by
    rcases duesOnly h with w|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact (e w).elim
    · norm_num
    · norm_num
    · norm_num
  have z : c = 3 := by
    by_contra ne
    linarith [sideUp (by decide) (show 4 ≤ c by omega), sideUp (by decide) (show 4 ≤ d by omega)]
  subst c
  have t : d ≤ 5 := by
    by_contra! t
    linarith [sideUp (by decide) (show 6 ≤ d by omega)]
  have l := (duesBounds a b).2
  have u := (duesBounds b 3).2
  by_cases g : d = 5
  · subst d
    have q : dues 3 5 = 0 := by norm_num [dues]
    have w : dues 5 a = 0 := by by_contra e'; have := duesOnly e'; omega
    linarith
  · linarith [(duesBounds 3 d).2,(duesBounds d a).2,
      sideUp (by omega : 0 < d) (show d ≤ 4 by omega)]

lemma dues4 {a b c d : ℕ} (h : dues a b ≠ 0)
    (hc : 3 ≤ c) (hd : 3 ≤ d) (uc : c ≤ 41) (ud : d ≤ 41)
    (k : (1:ℚ) < (a:ℚ)⁻¹ + (b:ℚ)⁻¹ + (c:ℚ)⁻¹ + (d:ℚ)⁻¹) :
    dues a b + dues b c + dues c d + dues d a ≤
      (a:ℚ)⁻¹ + (b:ℚ)⁻¹ + (c:ℚ)⁻¹ + (d:ℚ)⁻¹ - 1 := by
  rcases le_total c d with p|p
  · exact dues4aux h hc p ud k
  · have r := dues4aux (a := b) (b := a) (by rwa [duesSym]) hd p uc (by linarith)
    rw [duesSym b a, duesSym a d, duesSym d c, duesSym c b] at r
    linarith

lemma dues5aux {a b c d e : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b) (hc : 3 ≤ c)
    (hd : 3 ≤ d) (he : 3 ≤ e)
    (k : (3/2:ℚ) < (a:ℚ)⁻¹ + (b:ℚ)⁻¹ + (c:ℚ)⁻¹ + (d:ℚ)⁻¹ + (e:ℚ)⁻¹) :
    dues a b ≤ 1/200 ∧
      (3/2:ℚ) + 1/30 ≤ (a:ℚ)⁻¹ + (b:ℚ)⁻¹ + (c:ℚ)⁻¹ + (d:ℚ)⁻¹ + (e:ℚ)⁻¹ := by
  have ua := sideUp (by decide) ha
  have ub := sideUp (by decide) hb
  have uc := sideUp (by decide) hc
  have ud := sideUp (by decide) hd
  have ue := sideUp (by decide) he
  have no {x : ℕ} (h : 3 ≤ x) :
      (x:ℚ)⁻¹ = 1/3 ∨ (x:ℚ)⁻¹ ≤ 1/4 := by
    rcases h.eq_or_lt with rfl|h'
    · left; norm_num
    · right; linarith [sideUp (by decide) (show 4 ≤ x by omega)]
  constructor
  · unfold dues
    split
    · exact le_rfl
    split
    · rename_i w
      rcases w with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> linarith
    · norm_num
  · have lo {x : ℕ} (h : 3 ≤ x) (hx : 1/6 < (x:ℚ)⁻¹) : 1/5 ≤ (x:ℚ)⁻¹ := by
      have p : x ≤ 5 := by
        by_contra! p
        linarith [sideUp (by decide) (show 6 ≤ x by omega)]
      linarith [sideUp (by omega : 0 < x) p]
    have la := lo ha (by linarith)
    have lb := lo hb (by linarith)
    have lc := lo hc (by linarith)
    have ld := lo hd (by linarith)
    have le := lo he (by linarith)
    rcases no ha with za|za <;> rcases no hb with zb|zb <;>
      rcases no hc with zc|zc <;> rcases no hd with zd|zd <;>
      first | linarith | rcases no he with ze|ze <;> linarith

lemma dues5 {a b c d e : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b) (hc : 3 ≤ c)
    (hd : 3 ≤ d) (he : 3 ≤ e)
    (k : (3/2:ℚ) < (a:ℚ)⁻¹ + (b:ℚ)⁻¹ + (c:ℚ)⁻¹ + (d:ℚ)⁻¹ + (e:ℚ)⁻¹) :
    dues a b + dues b c + dues c d + dues d e + dues e a ≤
      (a:ℚ)⁻¹ + (b:ℚ)⁻¹ + (c:ℚ)⁻¹ + (d:ℚ)⁻¹ + (e:ℚ)⁻¹ - 3/2 := by
  have q := dues5aux ha hb hc hd he k
  linarith [q.1,q.2,(dues5aux hb hc hd he ha (by linarith)).1,
    (dues5aux hc hd he ha hb (by linarith)).1,
    (dues5aux hd he ha hb hc (by linarith)).1,
    (dues5aux he ha hb hc hd (by linarith)).1]

noncomputable def toll (d : G.Dart) : ℚ := dues (M.f d) (M.f d.symm)
noncomputable def outward (d : G.Dart) : ℚ := by
  classical
  exact if M.OnRim d.fst then M.toll d else 0

noncomputable def levy (k : ℕ) : ℚ := if 42 ≤ k then (k : ℚ)⁻¹ + 1/100 else 0

lemma tollR (d : G.Dart) : M.toll d = dues (M.f d) (M.f (M.r d)) := by
  rw [toll, M.bigSide]

lemma bigOutward {d : G.Dart} (h : M.OnRim d.fst) :
    M.outward d = M.toll d ∧ M.outward d.symm = 0 := by
  classical
  unfold outward
  rw [if_pos h]
  refine ⟨rfl,?_⟩
  split
  · rename_i h'
    unfold toll
    by_contra e
    have q := duesOnly e
    rw [SimpleGraph.Dart.symm_symm] at q
    exact M.noBoth h h' (by omega) (by omega)
  · rfl

lemma smallOutward (d : G.Dart) : M.outward d.symm ≤ M.toll d := by
  classical
  unfold outward toll
  rw [SimpleGraph.Dart.symm_symm, duesSym (M.f d.symm)]
  split
  · exact le_rfl
  · exact (duesBounds _ _).1

lemma smallTollAux {x : G.Dart} (h : ¬ M.OnRim x.fst) (p : M.toll x ≠ 0) :
    (∑ i ∈ Finset.range (M.deg x.fst), M.toll ((M.r ^ i) x)) ≤ M.k x.fst := by
  have z : ∀ d : G.Dart, d.fst = x.fst → M.f d ≤ 41 := by
    intro d e
    by_contra! t
    exact h ⟨d,t,e⟩
  have c := z (M.r (M.r x)) (by rw [M.rfst,M.rfst])
  have d := z (M.r (M.r (M.r x))) (by rw [M.rfst,M.rfst,M.rfst])
  have k := M.kpos x.fst
  have a := M.dmin x.fst
  have b := M.dmax x.fst
  rw [M.kform] at k ⊢
  rw [M.tollR] at p
  rcases (show M.deg x.fst = 3 ∨ M.deg x.fst = 4 ∨ M.deg x.fst = 5 by omega)
    with t|t|t
  · simp [t, Finset.sum_range_succ, pow_succ', Equiv.Perm.mul_apply, M.tollR, M.rim3 t]
    linarith [dues3 p (M.fmin _) c]
  · simp [t, Finset.sum_range_succ, pow_succ', Equiv.Perm.mul_apply, M.tollR, M.rim4 t] at k ⊢
    linarith [dues4 p (M.fmin _) (M.fmin _) c d (by linarith)]
  · simp [t, Finset.sum_range_succ, pow_succ', Equiv.Perm.mul_apply, M.tollR, M.rim5 t] at k ⊢
    linarith [dues5 (M.fmin x) (M.fmin (M.r x)) (M.fmin (M.r (M.r x)))
      (M.fmin (M.r (M.r (M.r x)))) (M.fmin (M.r (M.r (M.r (M.r x))))) (by linarith)]

lemma smallToll [DecidableRel G.Adj] (v : Fin n) (h : ¬ M.OnRim v) :
    ∑ d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v), M.toll d ≤ M.k v := by
  by_cases a : ∀ x : G.Dart, x.fst = v → M.toll x = 0
  · rw [Finset.sum_eq_zero (fun d hd => a d (Finset.mem_filter.mp hd).2)]
    exact (M.kpos v).le
  · push Not at a
    obtain ⟨x,rfl,p⟩ := a
    rw [M.sumAt]
    exact M.smallTollAux h p

lemma levyLow {a : ℕ} (h : a ≤ 6) : levy a = 0 := if_neg (by omega)

lemma levyD3 {a b : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b)
    (h : (a = 3 ∧ b ≤ 6) ∨ (a = 4 ∧ b = 4) ∨ (a ≤ 6 ∧ b = 3)) :
    (1/100:ℚ) ≤ 1 - 3/2 + (a:ℚ)⁻¹ + (b:ℚ)⁻¹ + dues a b := by
  rcases h with ⟨rfl,h⟩ | ⟨rfl,rfl⟩ | ⟨h,rfl⟩
  · interval_cases b <;> norm_num [dues]
  · norm_num [dues]
  · interval_cases a <;> norm_num [dues]

lemma largeTollAux {x : G.Dart} (h : M.Huge x) :
    (∑ i ∈ Finset.range (M.deg x.fst), levy (M.f ((M.r ^ i) x))) ≤ M.k x.fst +
      ∑ i ∈ Finset.range (M.deg x.fst), M.toll ((M.r ^ i) x) := by
  have u : 42 ≤ M.f x := h
  have l : 7 ≤ M.f x := by omega
  have e : levy (M.f x) = (M.f x:ℚ)⁻¹ + 1/100 := if_pos u
  rw [M.kform]
  rcases M.hugeCases h with ⟨t,p⟩ | ⟨t,a,b,c⟩
  · have a : M.f (M.r x) ≤ 6 := by omega
    have b : M.f (M.r (M.r x)) ≤ 6 := by omega
    simp [t, Finset.sum_range_succ, pow_succ', Equiv.Perm.mul_apply, M.tollR, M.rim3 t,
      e, levyLow a, levyLow b, (duesHigh l _).1, (duesHigh l _).2]
    linarith [levyD3 (M.fmin _) (M.fmin _) p]
  · simp [t, Finset.sum_range_succ, pow_succ', Equiv.Perm.mul_apply, M.tollR, M.rim4 t,
      a,b,c,e, levyLow (show 3 ≤ 6 by decide), (duesHigh l _).1, (duesHigh l _).2]
    norm_num [dues]
    linarith

lemma levyLocal [DecidableRel G.Adj] (v : Fin n) :
    (∑ d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v), levy (M.f d)) +
      (∑ d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v), M.outward d.symm) ≤
    M.k v + ∑ d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v), M.outward d := by
  by_cases h : M.OnRim v
  · have e (d : G.Dart) (hd : d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v)) :
        M.outward d = M.toll d ∧ M.outward d.symm = 0 :=
      M.bigOutward (by rwa [(Finset.mem_filter.mp hd).2])
    rw [Finset.sum_eq_zero (fun d hd => (e d hd).2), add_zero,
      Finset.sum_congr rfl (fun d hd => (e d hd).1)]
    obtain ⟨x,p,rfl⟩ := h
    rw [M.sumAt (fun d => levy (M.f d)), M.sumAt M.toll]
    exact M.largeTollAux p
  · have e (d : G.Dart) (hd : d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v)) :
        levy (M.f d) = 0 ∧ M.outward d = 0 := by
      have a := (Finset.mem_filter.mp hd).2
      exact ⟨if_neg (fun u => h ⟨d,u,a⟩), if_neg (by rwa [a])⟩
    rw [Finset.sum_eq_zero (fun d hd => (e d hd).1), zero_add,
      Finset.sum_eq_zero (fun d hd => (e d hd).2), add_zero]
    exact (Finset.sum_le_sum (fun d _ => M.smallOutward d)).trans (M.smallToll v h)

lemma levySum [DecidableRel G.Adj] : ∑ d, levy (M.f d) ≤ 2 := by
  let flip : Equiv.Perm G.Dart :=
    ⟨SimpleGraph.Dart.symm, SimpleGraph.Dart.symm, SimpleGraph.Dart.symm_involutive,
      SimpleGraph.Dart.symm_involutive⟩
  have e : (∑ d : G.Dart, M.outward d.symm) = ∑ d, M.outward d := Equiv.sum_comp flip M.outward
  have q := Finset.sum_le_sum (s := Finset.univ) (fun v _ => M.levyLocal v)
  simp only [Finset.sum_add_distrib, Finset.sum_fiberwise, M.gb, e] at q
  linarith

lemma levyFace [DecidableRel G.Adj] (d : G.Dart) :
    (M.f d : ℚ) * levy (M.f d) ≤ 2 := by
  have nn (e : G.Dart) : 0 ≤ levy (M.f e) := by unfold levy; split <;> positivity
  let s := Finset.range (M.f d)
  let L (i : ℕ) := (M.p ^ i) d
  have inj : Set.InjOn L s := by
    intro i hi j hj e
    exact M.pinj d (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) e
  have f (i : ℕ) : M.f (L i) = M.f d := by
    unfold L
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ', Equiv.Perm.mul_apply, M.fp, ih]
  have e := (Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun x => levy (M.f x)) (Finset.subset_univ (s.image L)) (fun x _ _ => nn x)).trans M.levySum
  rw [Finset.sum_image inj] at e
  simpa only [f, Finset.sum_const, s, Finset.card_range, nsmul_eq_mul] using e

end Map

lemma noBig {n : ℕ} {G : SimpleGraph (Fin n)} (M : Map G) (d : G.Dart) : M.f d ≤ 104 := by
  classical
  by_contra! h
  have e := M.levyFace d
  rw [Map.levy, if_pos (show 42 ≤ M.f d by omega), mul_add,
    mul_inv_cancel₀ (by exact_mod_cast (show M.f d ≠ 0 by omega))] at e
  have u : (104:ℚ) < M.f d := by exact_mod_cast h
  linarith

namespace Vertex

-- Use the largest face as the start of the cyclic word. The entries are
-- prices indexed by the two preceding, current and two following corners.
def code (x tag : ℕ) : ℕ :=
  if x = 3 then tag else if x ≤ 7 then x else if x ≤ 10 then 8 else
    if x = 11 ∨ x = 13 ∨ x = 19 ∨ x ≥ 40 then min x 42 else 14

abbrev Price := ℕ → ℕ → ℕ → ℕ → ℕ → ℤ

-- The common denominator for face sizes through 104. Each corner uses
-- 1/3 - 1/x of the curvature budget of a vertex surrounded by triangles.
def base : ℕ := 725301063514698899942645214354053893901390400
def spend (x : ℕ) : ℕ := base / 3 - base / x
def start (n : ℕ) : ℕ := base - n * (base / 6)

lemma base_pos : (0 : ℚ) < base := by exact_mod_cast (by decide : 0 < base)

lemma exact_div {x : ℕ} (h : 3 ≤ x) (u : x ≤ 104) :
    ((base / x : ℕ) : ℚ) = (base : ℚ) / x := by
  have hall : (List.range 105).all (fun i => decide (i = 0 ∨ base / i * i = base)) = true := by
    decide +kernel
  have hd : x = 0 ∨ base / x * x = base :=
    of_decide_eq_true (List.all_eq_true.mp hall x (List.mem_range.mpr (by omega)))
  rw [eq_div_iff (by positivity : (x : ℚ) ≠ 0)]
  exact_mod_cast (hd.resolve_left (by omega))

lemma unit_anti {x y : ℕ} (h : 0 < x) (u : x ≤ y) : base / y ≤ base / x :=
  (Nat.le_div_iff_mul_le h).mpr
    ((Nat.mul_le_mul_left _ u).trans (Nat.div_mul_le_self _ _))

lemma spend_eq {x : ℕ} (h : 3 ≤ x) (u : x ≤ 104) :
    (spend x : ℚ) = base * (1/3 - (x : ℚ)⁻¹) := by
  rw [spend, Nat.cast_sub (unit_anti (by decide : 0 < 3) h),
    exact_div h u, exact_div le_rfl (by decide)]
  push_cast
  ring

lemma start_eq {k : ℕ} (h : k ≤ 5) :
    (start k : ℚ) = base * (1 - (k : ℚ)/6) := by
  have hn : k * (base / 6) ≤ base :=
    (Nat.mul_le_mul_right _ (show k ≤ 6 by omega)).trans (Nat.mul_div_le _ _)
  rw [start, Nat.cast_sub hn, Nat.cast_mul, exact_div (by decide : 3 ≤ 6) (by decide)]
  push_cast
  ring

lemma budget (M : Map G) (maxf : ∀ d, M.f d ≤ 104) (d : G.Dart) :
    (∑ i ∈ Finset.range (M.deg d.fst), spend (M.f ((M.r ^ i) d))) < start (M.deg d.fst) ∧
    ((start (M.deg d.fst) -
      ∑ i ∈ Finset.range (M.deg d.fst), spend (M.f ((M.r ^ i) d)) : ℕ) : ℚ) =
      base * M.k d.fst := by
  have eq : (start (M.deg d.fst) : ℚ) -
      ((∑ i ∈ Finset.range (M.deg d.fst), spend (M.f ((M.r ^ i) d)) : ℕ) : ℚ) =
      base * M.k d.fst := by
    rw [start_eq (M.dmax _), Nat.cast_sum, M.kform]
    simp_rw [fun e => spend_eq (M.fmin e) (maxf e)]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    ring
  have hp := mul_pos base_pos (M.kpos d.fst)
  rw [← eq] at hp
  have h := lt_of_sub_pos hp
  have hs : (∑ i ∈ Finset.range (M.deg d.fst), spend (M.f ((M.r ^ i) d))) <
      start (M.deg d.fst) := by exact_mod_cast h
  exact ⟨hs, by rw [Nat.cast_sub hs.le, eq]⟩

-- Stop at the first face that exhausts the budget. Monotonicity of spend
-- guarantees that every larger face would fail as well.
def walk (b : ℕ) (g : ℕ → ℕ → ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => true
  | k+1, x =>
    if spend x < b then
      let f := g (b - spend x) x
      (if x = 3 then f 0 && f 1 && f 2 else f (code x 0)) && walk b g k (x+1)
    else true

def scan (m b : ℕ) (g : ℕ → ℕ → ℕ → Bool) : Bool := walk b g (m-2) 3

lemma walk_ok {b : ℕ} {g : ℕ → ℕ → ℕ → Bool} {k l x tag : ℕ}
    (h : walk b g k l = true) (hl : 3 ≤ l) (hx : l ≤ x) (hu : x < l + k)
    (ht : tag ≤ 2) (hs : spend x < b) : g (b - spend x) x (code x tag) = true := by
  induction k generalizing l with
  | zero => omega
  | succ k ih =>
    have hw : spend l < b := by
      unfold spend at hs ⊢
      have := unit_anti (show 0 < l by omega) hx
      omega
    rw [walk, if_pos hw, Bool.and_eq_true] at h
    obtain ⟨ha,hb⟩ := h
    by_cases he : l = x
    · subst l
      by_cases hv : x = 3
      · subst x
        rw [if_pos rfl, Bool.and_eq_true, Bool.and_eq_true] at ha
        interval_cases tag
        · exact ha.1.1
        · exact ha.1.2
        · exact ha.2
      · simpa only [code, if_neg hv] using ha
    · exact ih hb (by omega) (by omega) (by omega)

lemma scan_ok {m b : ℕ} {g : ℕ → ℕ → ℕ → Bool} {x tag : ℕ}
    (h : scan m b g = true) (hx : 3 ≤ x) (hu : x ≤ m)
    (ht : tag ≤ 2) (hs : spend x < b) : g (b - spend x) x (code x tag) = true :=
  walk_ok h le_rfl hx (by omega) ht hs

def valid (b : ℕ) (fee : ℤ) : Bool :=
  decide ((fee + 9580) * (base : ℤ) ≤ 1000000 * b)

lemma valid_ok {b : ℕ} {fee : ℤ} {k : ℚ}
    (h : valid b fee = true) (hk : (b : ℚ) = base * k) :
    1000000 * k - 9580 ≥ (fee : ℚ) := by
  have hi : (fee + 9580) * (base : ℤ) ≤ 1000000 * b := of_decide_eq_true h
  have hq : ((fee : ℚ) + 9580) * base ≤ 1000000 * (b : ℚ) := by exact_mod_cast hi
  rw [hk] at hq
  apply (mul_le_mul_iff_of_pos_right base_pos).mp
  linarith

def check3 (p : Price) : Bool :=
  scan 104 (start 3) fun b x a0 =>
  scan x b fun b _ a1 =>
  scan x b fun b _ a2 =>
  valid b (p a1 a2 a0 a1 a2 +
    p a2 a0 a1 a2 a0 +
    p a0 a1 a2 a0 a1)

lemma ok3 {p : Price} {k : ℚ} {x0 x1 x2 t0 t1 t2 : ℕ}
    (h : check3 p = true)
    (l0 : 3 ≤ x0) (u0 : x0 ≤ 104) (ht0 : t0 ≤ 2)
    (l1 : 3 ≤ x1) (u1 : x1 ≤ x0) (ht1 : t1 ≤ 2)
    (l2 : 3 ≤ x2) (u2 : x2 ≤ x0) (ht2 : t2 ≤ 2)
    (hs : spend x0 + spend x1 + spend x2 < start 3)
    (hk : ((start 3 - (spend x0 + spend x1 + spend x2) : ℕ) : ℚ) = base * k) :
    let a0 := code x0 t0
    let a1 := code x1 t1
    let a2 := code x2 t2
    1000000 * k - 9580 ≥
      (p a1 a2 a0 a1 a2 : ℚ) +
      (p a2 a0 a1 a2 a0 : ℚ) +
      (p a0 a1 a2 a0 a1 : ℚ) := by
  have h0 := scan_ok h l0 u0 ht0 (by omega)
  have h1 := scan_ok h0 l1 u1 ht1 (by omega)
  have h2 := scan_ok h1 l2 u2 ht2 (by omega)
  have hz := valid_ok h2 (k := k) (by simpa only [Nat.sub_sub, add_assoc] using hk)
  push_cast at hz
  exact hz

def check4 (p : Price) : Bool :=
  scan 104 (start 4) fun b x a0 =>
  scan x b fun b _ a1 =>
  scan x b fun b _ a2 =>
  scan x b fun b _ a3 =>
  valid b (p a2 a3 a0 a1 a2 +
    p a3 a0 a1 a2 a3 +
    p a0 a1 a2 a3 a0 +
    p a1 a2 a3 a0 a1)

lemma ok4 {p : Price} {k : ℚ} {x0 x1 x2 x3 t0 t1 t2 t3 : ℕ}
    (h : check4 p = true)
    (l0 : 3 ≤ x0) (u0 : x0 ≤ 104) (ht0 : t0 ≤ 2)
    (l1 : 3 ≤ x1) (u1 : x1 ≤ x0) (ht1 : t1 ≤ 2)
    (l2 : 3 ≤ x2) (u2 : x2 ≤ x0) (ht2 : t2 ≤ 2)
    (l3 : 3 ≤ x3) (u3 : x3 ≤ x0) (ht3 : t3 ≤ 2)
    (hs : spend x0 + spend x1 + spend x2 + spend x3 < start 4)
    (hk : ((start 4 - (spend x0 + spend x1 + spend x2 + spend x3) : ℕ) : ℚ) = base * k) :
    let a0 := code x0 t0
    let a1 := code x1 t1
    let a2 := code x2 t2
    let a3 := code x3 t3
    1000000 * k - 9580 ≥
      (p a2 a3 a0 a1 a2 : ℚ) +
      (p a3 a0 a1 a2 a3 : ℚ) +
      (p a0 a1 a2 a3 a0 : ℚ) +
      (p a1 a2 a3 a0 a1 : ℚ) := by
  have h0 := scan_ok h l0 u0 ht0 (by omega)
  have h1 := scan_ok h0 l1 u1 ht1 (by omega)
  have h2 := scan_ok h1 l2 u2 ht2 (by omega)
  have h3 := scan_ok h2 l3 u3 ht3 (by omega)
  have hz := valid_ok h3 (k := k) (by simpa only [Nat.sub_sub, add_assoc] using hk)
  push_cast at hz
  exact hz

def check5 (p : Price) : Bool :=
  scan 104 (start 5) fun b x a0 =>
  scan x b fun b _ a1 =>
  scan x b fun b _ a2 =>
  scan x b fun b _ a3 =>
  scan x b fun b _ a4 =>
  valid b (p a3 a4 a0 a1 a2 +
    p a4 a0 a1 a2 a3 +
    p a0 a1 a2 a3 a4 +
    p a1 a2 a3 a4 a0 +
    p a2 a3 a4 a0 a1)

lemma ok5 {p : Price} {k : ℚ} {x0 x1 x2 x3 x4 t0 t1 t2 t3 t4 : ℕ}
    (h : check5 p = true)
    (l0 : 3 ≤ x0) (u0 : x0 ≤ 104) (ht0 : t0 ≤ 2)
    (l1 : 3 ≤ x1) (u1 : x1 ≤ x0) (ht1 : t1 ≤ 2)
    (l2 : 3 ≤ x2) (u2 : x2 ≤ x0) (ht2 : t2 ≤ 2)
    (l3 : 3 ≤ x3) (u3 : x3 ≤ x0) (ht3 : t3 ≤ 2)
    (l4 : 3 ≤ x4) (u4 : x4 ≤ x0) (ht4 : t4 ≤ 2)
    (hs : spend x0 + spend x1 + spend x2 + spend x3 + spend x4 < start 5)
    (hk : ((start 5 - (spend x0 + spend x1 + spend x2 + spend x3 + spend x4) : ℕ) : ℚ) = base * k) :
    let a0 := code x0 t0
    let a1 := code x1 t1
    let a2 := code x2 t2
    let a3 := code x3 t3
    let a4 := code x4 t4
    1000000 * k - 9580 ≥
      (p a3 a4 a0 a1 a2 : ℚ) +
      (p a4 a0 a1 a2 a3 : ℚ) +
      (p a0 a1 a2 a3 a4 : ℚ) +
      (p a1 a2 a3 a4 a0 : ℚ) +
      (p a2 a3 a4 a0 a1 : ℚ) := by
  have h0 := scan_ok h l0 u0 ht0 (by omega)
  have h1 := scan_ok h0 l1 u1 ht1 (by omega)
  have h2 := scan_ok h1 l2 u2 ht2 (by omega)
  have h3 := scan_ok h2 l3 u3 ht3 (by omega)
  have h4 := scan_ok h3 l4 u4 ht4 (by omega)
  have hz := valid_ok h4 (k := k) (by simpa only [Nat.sub_sub, add_assoc] using hk)
  push_cast at hz
  exact hz

def check (p : Price) : Bool := check3 p && check4 p && check5 p

theorem cost (M : Map G) (maxf : ∀ d, M.f d ≤ 104) (tag : G.Dart → ℕ)
    (ht : ∀ d, tag d ≤ 2) (price : ℕ → ℕ → ℕ → ℕ → ℕ → ℤ)
    (h : check price = true) (d : G.Dart) :
    let c := fun e => code (M.f e) (tag e)
    let fee := fun e => price (c (M.r⁻¹ (M.r⁻¹ e))) (c (M.r⁻¹ e)) (c e)
      (c (M.r e)) (c (M.r (M.r e)))
    1000000 * M.k d.fst - 9580 ≥
      ∑ i ∈ Finset.range (M.deg d.fst), (fee ((M.r ^ i) d) : ℚ) := by
  classical
  intro c fee
  let S := Finset.univ.filter (fun e : G.Dart => e.fst = d.fst)
  have hd : d ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  obtain ⟨e, he, big⟩ := Finset.exists_max_image S M.f ⟨d, hd⟩
  have heq : e.fst = d.fst := (Finset.mem_filter.mp he).2
  rw [← M.sumAt (fun x => (fee x : ℚ)) d, ← heq, M.sumAt (fun x => (fee x : ℚ)) e]
  have ub (i : ℕ) : M.f ((M.r ^ i) e) ≤ M.f e :=
    big _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (M.rpowfst e i).trans heq⟩)
  have ri (x : G.Dart) : M.r⁻¹ (M.r x) = x := M.r.symm_apply_apply x
  have rr := M.rper e
  obtain ⟨hs,hk⟩ := budget M maxf e
  have hlo := M.dmin e.fst
  have hhi := M.dmax e.fst
  simp only [check, Bool.and_eq_true] at h
  have hdg : M.deg e.fst = 3 ∨ M.deg e.fst = 4 ∨ M.deg e.fst = 5 := by omega
  rcases hdg with hn | hn | hn
  · rw [hn] at rr hs hk ⊢
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      pow_succ', Equiv.Perm.mul_apply, pow_zero, Equiv.Perm.one_apply] at rr hs hk ⊢
    have back : M.r⁻¹ e = (M.r (M.r e)) := by
      apply M.r.injective
      exact (M.r.apply_symm_apply e).trans rr.symm
    have ub1 : M.f (M.r e) ≤ M.f e := by
      simpa only [pow_succ', Equiv.Perm.mul_apply, pow_zero, Equiv.Perm.one_apply] using ub 1
    have ub2 : M.f (M.r (M.r e)) ≤ M.f e := by
      simpa only [pow_succ', Equiv.Perm.mul_apply, pow_zero, Equiv.Perm.one_apply] using ub 2
    have hz := ok3 h.1.1 (M.fmin e) (maxf e) (ht e)
      (M.fmin _) ub1 (ht (M.r e))
      (M.fmin _) ub2 (ht (M.r (M.r e)))
      hs hk
    simpa only [fee, c, ri, back, rr] using hz
  · rw [hn] at rr hs hk ⊢
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      pow_succ', Equiv.Perm.mul_apply, pow_zero, Equiv.Perm.one_apply] at rr hs hk ⊢
    have back : M.r⁻¹ e = (M.r (M.r (M.r e))) := by
      apply M.r.injective
      exact (M.r.apply_symm_apply e).trans rr.symm
    have ub1 : M.f (M.r e) ≤ M.f e := by
      simpa only [pow_succ', Equiv.Perm.mul_apply, pow_zero, Equiv.Perm.one_apply] using ub 1
    have ub2 : M.f (M.r (M.r e)) ≤ M.f e := by
      simpa only [pow_succ', Equiv.Perm.mul_apply, pow_zero, Equiv.Perm.one_apply] using ub 2
    have ub3 : M.f (M.r (M.r (M.r e))) ≤ M.f e := by
      simpa only [pow_succ', Equiv.Perm.mul_apply, pow_zero, Equiv.Perm.one_apply] using ub 3
    have hz := ok4 h.1.2 (M.fmin e) (maxf e) (ht e)
      (M.fmin _) ub1 (ht (M.r e))
      (M.fmin _) ub2 (ht (M.r (M.r e)))
      (M.fmin _) ub3 (ht (M.r (M.r (M.r e))))
      hs hk
    simpa only [fee, c, ri, back, rr] using hz
  · rw [hn] at rr hs hk ⊢
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      pow_succ', Equiv.Perm.mul_apply, pow_zero, Equiv.Perm.one_apply] at rr hs hk ⊢
    have back : M.r⁻¹ e = (M.r (M.r (M.r (M.r e)))) := by
      apply M.r.injective
      exact (M.r.apply_symm_apply e).trans rr.symm
    have ub1 : M.f (M.r e) ≤ M.f e := by
      simpa only [pow_succ', Equiv.Perm.mul_apply, pow_zero, Equiv.Perm.one_apply] using ub 1
    have ub2 : M.f (M.r (M.r e)) ≤ M.f e := by
      simpa only [pow_succ', Equiv.Perm.mul_apply, pow_zero, Equiv.Perm.one_apply] using ub 2
    have ub3 : M.f (M.r (M.r (M.r e))) ≤ M.f e := by
      simpa only [pow_succ', Equiv.Perm.mul_apply, pow_zero, Equiv.Perm.one_apply] using ub 3
    have ub4 : M.f (M.r (M.r (M.r (M.r e)))) ≤ M.f e := by
      simpa only [pow_succ', Equiv.Perm.mul_apply, pow_zero, Equiv.Perm.one_apply] using ub 4
    have hz := ok5 h.2 (M.fmin e) (maxf e) (ht e)
      (M.fmin _) ub1 (ht (M.r e))
      (M.fmin _) ub2 (ht (M.r (M.r e)))
      (M.fmin _) ub3 (ht (M.r (M.r (M.r e))))
      (M.fmin _) ub4 (ht (M.r (M.r (M.r (M.r e)))))
      hs hk
    simpa only [fee, c, ri, back, rr] using hz

end Vertex

namespace Cert

def valid (x : ℕ) : Prop := x ∈ [0,1,2,4,5,6,7,8,11,13,14,19,40,41,42]
def pr (x : ℕ) : ℕ := if x ≤ 2 then 1 else if x = 4 then 2 else 0

abbrev Transfer := ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℤ

def cycles (price : Vertex.Price) (pay : Transfer) : Prop :=
  ∀ (m : ℕ), 3 ≤ m → m ≤ 104 →
  ∀ (a b c d e : ℕ → ℕ),
  (∀ i, valid (a i)) → (∀ i, valid (b i)) → (∀ i, valid (c i)) →
  (∀ i, valid (d i)) → (∀ i, valid (e i)) →
  (∀ i, max 3 (c i) = max 3 (Vertex.code m 0)) →
  (∀ i, max 3 (d i) = max 3 (b (i+1))) →
  (∀ i, d i ≤ 2 → d i = pr (a (i+1))) →
  (∀ i, b (i+1) ≤ 2 → b (i+1) = pr (e i)) →
  a m = a 0 → b m = b 0 → c m = c 0 → d m = d 0 → e m = e 0 →
  (0 : ℤ) ≤ ∑ i ∈ Finset.range m, (price (a i) (b i) (c i) (d i) (e i) +
    pay (max 3 (c i)) (max 3 (d i)) (b i) (e i) (d (i+1)) (a (i+1)))

def cancels (pay : Transfer) : Prop :=
  ∀ f g u a v b, pay f g u a v b + pay g f b v a u = 0
end Cert

namespace DP

-- A matrix bounds the cost of a path of a specified length from below.
-- Keep the bias on both charges to compute over natural numbers.
abbrev Matrix := ℕ → ℕ → ℕ

def bounds (s : ℕ) (c : Matrix) (n : ℕ) (m : Matrix) : Prop :=
  ∀ a : ℕ → ℕ, (∀ i, a i < s) →
    m (a 0) (a n) ≤ ∑ i ∈ Finset.range n, c (a i) (a (i+1))

def tab (s : ℕ) (m : Matrix) : Matrix :=
  let l := List.range s
  let rows := l.map fun i => l.map (m i)
  fun i j => ((rows[i]?.getD [])[j]?).getD 0

lemma tab_eq {s i j : ℕ} (m : Matrix) (hi : i < s) (hj : j < s) :
    tab s m i j = m i j := by
  unfold tab
  simp [hi, hj]

-- The minimum of x and y is x - (x - y) with truncated subtraction.
def through (m t : Matrix) (i j : ℕ) : ℕ → ℕ
  | 0 => m i 0 + t 0 j
  | k+1 =>
    let x := m i k + t k j
    x - (x - through m t i j k)

lemma through_le (m t : Matrix) (i j : ℕ) {k s : ℕ} (h : k < s) :
    through m t i j s ≤ m i k + t k j := by
  induction s with
  | zero => omega
  | succ s ih =>
    rw [through]
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | rfl
    · have := ih h
      omega
    · exact Nat.sub_le _ _

def mul (s : ℕ) (m t : Matrix) : Matrix :=
  tab s (fun i j => through m t i j s)

lemma bounds.mul {s k l : ℕ} {c m t : Matrix}
    (hm : bounds s c k m) (ht : bounds s c l t) :
    bounds s c (k+l) (DP.mul s m t) := by
  intro a ha
  rw [DP.mul, tab_eq _ (ha 0) (ha _), Finset.sum_range_add]
  refine (through_le m t _ _ (ha k)).trans (add_le_add (hm a ha) ?_)
  simpa only [Nat.add_zero, Nat.add_assoc] using
    ht (fun i => a (k+i)) (fun i => ha (k+i))

def power (s : ℕ) (m : Matrix) : ℕ → ℕ → Matrix
  | 0, _ => m
  | fuel+1, n =>
    if n ≤ 1 then m else
      let half := power s m fuel (n/2)
      let sq := mul s half half
      if n % 2 = 0 then sq else mul s sq m

lemma bounds.power {s : ℕ} {c m : Matrix} (hm : bounds s c 1 m)
    (fuel n : ℕ) (h : n ≤ fuel) (hp : 0 < n) :
    bounds s c n (DP.power s m fuel n) := by
  induction fuel generalizing n with
  | zero => omega
  | succ fuel ih =>
    rw [DP.power]
    by_cases hsmall : n ≤ 1
    · rw [if_pos hsmall, show n = 1 by omega]
      exact hm
    rw [if_neg hsmall]
    have half := ih (n/2) (by omega) (by omega)
    by_cases he : n % 2 = 0
    · simp only [if_pos he]
      have sq := half.mul half
      rw [show n/2+n/2 = n by omega] at sq
      exact sq
    · simp only [if_neg he]
      have odd := (half.mul half).mul hm
      rw [show n/2+n/2+1 = n by omega] at odd
      exact odd

-- The diagonal of the nth min-plus power gives lower bounds for each closed
-- walk of length n, including those that revisit a state.
def check (s n : ℕ) (c : Matrix) : Bool :=
  let m := power s (tab s c) n n
  (List.range s).all fun i => decide (n * 2000000 ≤ m i i)

theorem good (s n : ℕ) (c : Matrix) (h : check s n c = true)
    (a : ℕ → ℕ) (ha : ∀ i, a i < s) (hc : a n = a 0) :
    0 ≤ ∑ i ∈ Finset.range n, ((c (a i) (a (i+1)) : ℤ) - 2000000) := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    sub_nonneg, ← Nat.cast_sum]
  suffices n * 2000000 ≤ ∑ i ∈ Finset.range n, c (a i) (a (i+1)) by exact_mod_cast this
  by_cases hn : n = 0
  · simp [hn]
  have one : bounds s c 1 (tab s c) := by
    intro b hb
    rw [tab_eq _ (hb _) (hb _)]
    simp
  have low := one.power n n le_rfl (by omega) a ha
  rw [hc] at low
  refine le_trans ?_ low
  exact of_decide_eq_true (List.all_eq_true.mp h (a 0) (List.mem_range.mpr (ha 0)))

end DP

namespace Cert

-- The state of a boundary edge records only a class of side labels.
-- Use the minimum charge over both classes. This can only decrease the
-- cost of a closed walk, so a lower bound in this smaller graph suffices.
-- Both tables are symmetric. Row j stores the j+1 entries at or below
-- the diagonal, with a bias of one million in each 24-bit field.
def fieldAt (w n i : ℕ) : ℕ := (w >>> (n*i)) % 2^n

def raw (w i j : ℕ) : ℕ :=
  let b := max i j
  fieldAt w 24 (b*(b+1)/2 + min i j)

def readCharge (w i j : ℕ) : ℤ := (raw w i j : ℤ) - 1000000

def width : ℕ → ℕ
  | 3 => 21
  | 4 => 18
  | 5 => 13
  | 7 => 10
  | 11 => 18
  | 13 => 4
  | 19 => 4
  | 40 => 7
  | 41 => 10
  | _ => 1

def cornerData : ℕ → ℕ
  | 3 => 5332965525352812950403027697072071193738268331487492805727303223436994880625636665793482701313832790221414006779064532680465849187918294945740767273686302461254074012058141670914411299579326612954639245563152890923090007724323395763492766648686092322887602194395431997550562480699385418603146199200491006178695815772018423716667279734369894776792603538585598918230593874314548441116549867356101894318693540664063543902563907517628728458715968283447032065608489856045383945850638142848297751248742244023299911821298610575555606230970251737651946788528547556796214736117991175244377285781182329420068311441259095530050799691188336569962879321820811674873788058799262820975889312541709390662083976884998555862685011164721580133123398992503807875118290241362812417035408898445954755345109290309513118209959860311312407909674808786179468499884678675958987463024646625474100816054617685632354646570856320081216605397527891411124605584547576608324782087607102441417747905780385080409438603541865743844205634180434525495325388349605801137558912094444553020613257405019028489169667519732057451872828190699658065609214151823849866673394057411050563321179808340227036765221151979227373830765351387500718453666815772228981170047313847353021944980705273728943274086833861151315280969443373797597962752901830556446859680336807516969262099355364261527882431008651311687929799223144326708666578753737024972632324721215623417612437413696121342849734041972877369889370795652765460730910996386940288011317098553711622874181177005906616001154314669846599296932159122696396423247211738342861861386719687216444153893397944273519162464064836956799544724451086614698459077974312338961210494971
  | 4 => 175297216496268150515087017325462793517587950402819104694193970151042005770797226982326703353861360439616857774538918655555943391196405052808423377979566013947834300624214886399587630813200249563974034804226662020488649880530429436106825878335355656624261933133567199274974510662192773579344748172670407756021280845602088651786187622775477951664135442720089039014745586406804839765537683068414959773488194194383703928881498120337136518273299455159370458595590225763833460386268770669455056644292347710059863342099528472817161770191705143828692818515412842452089188535599546304463153650630776543732200132423547840497018678731186958834895509122300761308307630098676460127783632867882209135919963718103428787827600311289868771554446283272745966526130356072912279296196958072147887024016858855469972438910518678570633710326544184293817142712146534941631384815816201502041475609021176847896281068983838898064056612464610691391489520261472473217920459742496786277498762129038824377987881457557335312031077835377645103135069671579544006343517243543049977465169538830227365459131961601566622126492565740480708994351842857364761131366197072722586870218267959548333865480836248235103532660415114176049234801786809456252618220243262451426253561235
  | 5 => 1845794490132434956250101912765402487295894713731162846591972754058188520084332965453341159803200318277790990131614298590408372160071334538933904214810747358616628439393406216245859048259133779009857076527827993227550121211707451837754410801699104480775908966250515871286172943208838296952459733632529481494123653897854821400116853620888993100621143781369233957381887363693010076475562250041398852689825343429123983107824689590614229612916754205956132063578869399948891559364555505748992459084023310527185315164261031272083199449966627435738962399787052500445981092758651375133769939094621451204596291670153605629128552868285031179736914349747372086141077052
  | 7 => 15006074269241299572384273634817332062038932645660519756150837005864520454798327680183256673202548810070092830422942360352956269119855053625085387649015899983600710022673534914068892857613164187573760158245326432211481952499158448824824511292482812685925241760020459196477559461837926052214649399026348336268028850574792805697372127397145671809904512791694285723064202073256276800280456914759797248
  | 11 => 175297216496268150515087017325462793517587950402819104694193970151042005770797226982326703353861360439616857774538918655555943391196405052808423377979566013947834300624214886399587630813202538664830496317407324367145525042163163356789800154477851862184403500832049284309306784792750421337083960110545892395462056203087364185489774114985120018282277905189874428312034951586749912547238730683241326041516013003958421593142722043331952263754322552760960702760271586620692850885478468345337084428413138897521300665179765904995554911314445502198883244940171159579261720118303955497070181719139973413036646822763741701839671308535403055678170248515751966125839894307956277743792719884396300950912764251754705365718331175792390177498503208503732026845934406928751594140799242136710698900417202095425916818011724514203045901094106890356503648445205546260440793989958398912218842142153212758289587827678029723924755793236379392639522675252203214420495744100839677809805085607081609237679946100237057138782946775460036057849055032796880364680506795528993664337980801661699568159994593306713560421230180054572947729527407326520900251474072064938245305293289568407697319259103440284015122838293502696024314120558844417295333503911035332451418207149
  | 13 => 1158435277402252258519442738748481418048366315444632708131354027123286496
  | 19 => 1158435277402252258519442738748481417255920529659942612623069053916758594
  | 40 => 12847833545014656319639786321011690116564531028264351520454323525488683943775515947362775803757833204231432932526282499508165844592645461438075263151055592730365902723964785454232273068124519951236028625
  | 41 => 15006074269241299572384273634817332062038932645660519756150837005864520454798327680183256673200917659757119441275953028771804396444856763285404339525046667519321619009153300266706860231553330290103277778394770653717472610744347472917537790027204784023343609230076635078826267640354830204190070157482289858147924993299895184616200866872803761648073020435427109807764639011570979168238647641440742997
  | _ => 0

def edgeData : ℕ → ℕ
  | 4 => 14342499531512848678507119599356046742348105032957926747706779375994345926701591298554003001679565854150470181553184253636395368370758648949486349604658588959396845478567813671366258584611567796334242454415491749106433312412906240924669790020235908471638692914027408872253186178427047410439258540212133821775368107681883089897657121448495631517293691809757118101588178300337928438219214881780427207854881358091039590690702659044528082132949708718649661545657632056982115790023250275347665687816090373240183312196459774547688122272923203832371795162937384582544124291222593890848889858534381325239009764842484624535864688918734150857289524455585054037351772611411836428195840739348554915787162201796640144899764197560195186217061150789735195227976705300739189462023292235915038094976244113118454804252449033843520286494520529190322669957087172666974973223832380808334760715438433936089243630004393783784122435796049950928789397246872115775749092971520387895483499542801771562885298879256117520627158535593792467747931059604031148841680959649164370605343144234630564571986027760404739794628201162491122715697159686677168821587356114762686390685626803490999298275105267923337477062774773904479007325515021972424454374949259202146960621485
  | 5 => 151019549192653769147735611044442021687845931123458778357525043513851788006899969900727913074809309872514979117773736799856354328723885231627988584250456841508552670145293601470296344463365280224640078354795722157204985356897488762364925094629891138386212967458124367814413452527626918518781861394642156345247648687257171279831977265309091992966436459890564177156781619098609070622884282343641792571502116868268016566053267514539717183459247060101880407427685771833336999610924682990404750475695457133315262189786376767811522473194260464008749960383522392015487662880966682929539488379929737215388836594188841555872581938537331941848894426365008506080150080
  | 7 => 1227769712937924510467804206485054441439549034644951616412341209570733491833437607233150207419442131633514140319989404634211243401645357063769607866373430414046474477608430248279502169794540405442718536318527640251653831818308628284342754920325212997148178234724289181348495013985781246478043420970835261719145936318477504218349538196694640759656814932219932718651261150952399342949772827443544640
  | 11 => 14342499531512848678507119599356046742348105032957926747706779375994345926701591298554003001679565854150470181553184253636395368370758648949486349604658588959396845478567813671366258584611567796334242454415491749106433312412906240924669790020235908471638678451978901613485683692455984863949624181662909364666095266513938046883608505795482627049636447954169999937061011762702183532940465611678852161012750853207853103905628273122541561774796165285235994666469068613524050685137180551577861352005620583444164154954097839284158379024572914545296481714888221182104950056992724719646010594408491847705758700655909180186054573670366505308308347077960168755475628402440686118614319465332986576279039988805929582320852592417046266554082177433007441668488280117476151846322059613245206812369911532832106031394489765431889420774242534928883705079988134346168723707114149945926454074358414520456571094790895155096935210870341792461767149328654973553495768687333151392490294775666841883441225572906917300247554105601033132555669945052429491205442259636403053854366371818605864675347132321768856246379109643637538503473268202451563669353279695450287245314217708715157584449065892643049736839372609118421011482054633658905122086653727692377368811712
  | 13 => 94781068151093366606136224079554130531012955806510326029246634394600000
  | 19 => 94781068151093366606136224079554130531012955806510326029246634394600000
  | 40 => 1051186380955744607970527971719138282264370720494356345668603883394765177781706426285200357828951359290805056676172143243905985458701096312352280115877158936618677635534890363469773617181155800646146240
  | 41 => 1227769712937924510467804206485054441439549034644951616412341209570733491833437607233150207419442131633514140319989404634211243401645357063769607866373430414046474477608430248279502169794540405442718536318527640251653831818308628284342754920325212997146317527479185639943856150654427829400548246015259285805297666695085274554937232102445779197257891184667969296038915654668997719461664325479422144
  | _ => 0

def plainData : ℕ → ℕ
  | 4 => 1431055326081138310688436630191782529902774357430411967598609574279503183098770605339077390159950355649408376677875711328359335473
  | 5 => 804968621123680108724724304072758414417321590366821501774902798839469943048509827363349419442595647184251074247078843439999496588
  | 7 => 804881276271658669549397716188450653959735755068730105596430639254735663074245337837389621845964228221544686252857810468765738281
  | 11 => 1520496283872704922994614230013949127690949363915770379932198479691889104280504373925101169838689261458338421104858773378152580657
  | 13 => 268322873624594986410814275884814551945461652455724184693917378769156900755383124810320103816486800140947271312186314134675098723
  | 19 => 268322873624594986410814275884814551945461652455724184693917378769156900755383124810320103816529636589950316540924493247588437091
  | 40 => 536645747249189972821628551769629103890923304911448369387834757538313801510766249620640207633059273180140195382019268330406484166
  | 41 => 804968620873784959232442827654443655836384957367172554081752136307470702266149374430960311449588909770210312533749025435897079081
  | _ => 0

def markedData : ℕ → ℕ
  | 4 => 9421388134001780455429291832322950615492740452160560426688277390901412269225107101268294153539092265343244623098233444312042438054158175942116342235661419017707350513931497042748481283197770752
  | 5 => 4711197108273624529732830269129593340014927545003902376474915171689684734080855911110276501288427858808329837966719838606799833509869145466251254552157417214991766579425465155937308502876225536
  | 7 => 41210290871017414019989473669330679911501992186600882726471026571167000211810700334040184305117156677585182320007320131627101923371165790395868512011000149745286349357046761626387020733314236416
  | 11 => 80063474064079812869057979145192209056190821534564602021842240833910222161446451824186113200325800231502254314405919686348959926979317435558265805950360963082773300597768562908584732756542488576
  | 40 => 28257696728498757483196933815950191431596770109410435502385286561297489156574668305323540612765877919971373120447912868191747140274762331476945948562320569399550661420440051290427633149582245888
  | 41 => 42386545092748136224795400723925287147395155164115653152164936210324983087514423598743811619116383651214245414841012628011982095424781493670633546671169026551665100678313375220840753835975639040
  | _ => 0

def corner (f i j : ℕ) : ℤ := readCharge (cornerData f) i j
def edge (f i j : ℕ) : ℤ := readCharge (edgeData f) i j

def useFace (f : ℕ) : Bool := [4,5,7,11,13,19,40,41].contains f
def feat (f g u a : ℕ) : ℕ :=
  if g = 4 then
    if f = 5 then (if a ≤ 2 then 1 else 0)
    else if f = 11 ∧ u = 2 then 1 else 0
  else 0
def flag (f g u a : ℕ) := feat f g u a + feat g f a u

def plain (f g t : ℕ) : ℕ := fieldAt (plainData f) 5 (2*g+t)
def marked (f t a : ℕ) : ℕ := fieldAt (markedData f) 5 (43*t+a)
def side (f u g a : ℕ) : ℕ :=
  if g ≤ 2 then marked f g a else plain f g (flag f g u a)
def tri (g a : ℕ) : ℕ :=
  if g ≤ 2 then 3 * pr a + g else 9 + [4,5,6,7,8,11,13,14,19,40,41,42].idxOf g
def flip (i : ℕ) : ℕ := if i < 9 then i % 3 * 3 + i / 3 else i
def label (i : ℕ) : ℕ :=
  if i < 9 then i % 3 else [4,5,6,7,8,11,13,14,19,40,41,42][i-9]?.getD 0

def price (a b c d e : ℕ) : ℤ :=
  let f := max 3 c
  if f = 3 then corner 3 (tri b a) (tri d e)
  else if useFace f then corner f (side f d b a) (side f b d e)
  else 0

def square : ℕ → ℕ → ℕ → ℤ
  | 5, 0, 0 => -4
  | 5, 0, 1 => 164
  | 11, 0, 1 => 7544
  | 11, 1, 1 => -6654
  | _, _, _ => 0

def triangle : ℕ → ℕ → ℕ → ℤ
  | 4, 3, 3 => -659
  | 41, 3, 3 => 3490
  | 4, 3, 53 => 2
  | 4, 3, 11 => 8391
  | 11, 3, 4 => 1371
  | 4, 8, 53 => -3466
  | 4, 11, 53 => -12691
  | 5, 3, 7 => 505
  | 7, 3, 5 => -1028
  | 4, 53, 53 => 663
  | 40, 3, 7 => -9135
  | 41, 3, 7 => -30946
  | 11, 3, 11 => 376
  | 11, 3, 13 => -1202
  | 4, 8, 11 => 3480
  | 11, 4, 11 => -444
  | 11, 4, 14 => 2207
  | 11, 4, 13 => 4288
  | 7, 5, 5 => 1028
  | 11, 11, 14 => -376
  | 11, 11, 13 => -1578
  | _, _, _ => 0

def mark (f a : ℕ) : ℕ := if f = 4 ∧ a = 2 then 53 else max 3 a

def bonus (f a b : ℕ) : ℤ :=
  if useFace f then triangle f (min (mark f a) (mark f b)) (max (mark f a) (mark f b))
  else 0

def link (f g x y : ℕ) : ℤ :=
  if useFace f ∧ useFace g then
    (if g = 4 then square f (min x y) (max x y) else 0) -
    (if f = 4 then square g (min y x) (max y x) else 0)
  else 0

def pay (f g u a v b : ℕ) : ℤ :=
  if f = 3 then -bonus g v u
  else if g = 3 then bonus f a b
  else link f g (flag f g u a) (flag f g v b)

lemma pay_ok : cancels pay := by
  intro f g u a v b
  by_cases hf : f = 3
  · subst f
    by_cases hg : g = 3
    · subst g; simp [pay, bonus, useFace]
    simp [pay, hg]
  by_cases hg : g = 3
  · simp [pay, hf, hg]
  have flipFlag (f g u a : ℕ) : flag g f a u = flag f g u a := Nat.add_comm _ _
  simp only [pay, if_neg hf, if_neg hg, flipFlag f g v b, flipFlag f g u a, link,
    and_comm (a := useFace g = true)]
  split <;> simp

def codes := [0,1,2,4,5,6,7,8,11,13,14,19,40,41,42]
def largeCodes := [4,5,6,7,8,11,13,14,19,40,41,42]

lemma large {x : ℕ} (h : valid x) (hx : ¬x ≤ 2) : x ∈ largeCodes := by
  change x ∈ 0 :: 1 :: 2 :: largeCodes at h
  simp only [List.mem_cons] at h
  rcases h with rfl | rfl | rfl | h <;> omega

lemma flag_lt (f g u a : ℕ) : flag f g u a < 2 := by
  unfold flag feat
  split_ifs <;> omega

def checkMarks (f : ℕ) : Bool :=
  codes.all fun a => codes.all fun b =>
    let i := marked f (pr b) a
    let j := marked f (pr a) b
    decide (i < width f ∧ j < width f ∧ edge f i j ≤ bonus f a b)

def checkPlain (f : ℕ) : Bool :=
  largeCodes.all fun g => (List.range 2).all fun x => (List.range 2).all fun y =>
    let i := plain f g x
    let j := plain f g y
    decide (i < width f ∧ j < width f ∧ edge f i j ≤ link f g x y)

-- A boundary step traverses a corner and then an edge. Minimize over
-- their shared label to obtain a lower bound from one corner to the next.
def matrix (f : ℕ) : DP.Matrix :=
  DP.mul (width f) (raw (cornerData f)) (raw (edgeData f))

def checkFace (f : ℕ) : Bool :=
  checkMarks f && checkPlain f && DP.check (width f) f (matrix f)

lemma edge_le {f : ℕ} (h : checkFace f = true)
    (u v : ℕ) {g a k b : ℕ} (hg : valid g) (ha : valid a) (hk : valid k) (hb : valid b)
    (hf : f ≠ 3)
    (he : max 3 g = max 3 k) (h1 : g ≤ 2 → g = pr b) (h2 : k ≤ 2 → k = pr a) :
    side f u g a < width f ∧ side f v k b < width f ∧
    edge f (side f u g a) (side f v k b) ≤ pay f (max 3 g) u a v b := by
  simp only [checkFace, Bool.and_eq_true] at h
  have hg3 : g ≠ 3 := by rintro rfl; exact absurd hg (by unfold valid; decide)
  have hk3 : k ≠ 3 := by rintro rfl; exact absurd hk (by unfold valid; decide)
  by_cases h₀ : g ≤ 2
  · have h₁ : k ≤ 2 := by omega
    have hm := List.all_eq_true.mp (List.all_eq_true.mp h.1.1 a ha) b hb
    simp only [side, if_pos h₀, if_pos h₁, pay, if_neg hf,
      show max 3 g = 3 by omega]
    rw [h1 h₀, h2 h₁]
    exact of_decide_eq_true hm
  · have heq : g = k := by omega
    subst k
    have hm := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
      h.1.2 g (large hg h₀)) _ (List.mem_range.mpr (flag_lt f g u a))) _
        (List.mem_range.mpr (flag_lt f g v b))
    simp only [side, if_neg h₀, pay, if_neg hf, show max 3 g = g by omega, if_neg hg3]
    exact of_decide_eq_true hm

lemma vc : Vertex.check price = true := by
  simp only [Vertex.check, Bool.and_eq_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;> decide +kernel

lemma tested4 : checkFace 4 = true := by decide +kernel

lemma tested5 : checkFace 5 = true := by decide +kernel

lemma tested7 : checkFace 7 = true := by decide +kernel

lemma tested11 : checkFace 11 = true := by decide +kernel

lemma tested13 : checkFace 13 = true := by decide +kernel

lemma tested19 : checkFace 19 = true := by decide +kernel

lemma tested40 : checkFace 40 = true := by decide +kernel

lemma tested41 : checkFace 41 = true := by decide +kernel

-- A triangular side facing another triangle has two ternary labels.
-- Reversing it exchanges them. Other sides only need the face class.
lemma triLabel {g a : ℕ} (hg : valid g) (ha : valid a) :
    tri g a < 21 ∧ label (tri g a) = g := by
  have t : (codes.all fun u => codes.all fun w =>
      decide (tri u w < 21 ∧ label (tri u w) = u)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp t g hg) a ha)

lemma triFlip {g a k b : ℕ} (hg : valid g) (hk : valid k)
    (he : max 3 g = max 3 k) (h1 : g ≤ 2 → g = pr b) (h2 : k ≤ 2 → k = pr a) :
    tri k b = flip (tri g a) := by
  have hg3 : g ≠ 3 := by rintro rfl; exact absurd hg (by unfold valid; decide)
  have hk3 : k ≠ 3 := by rintro rfl; exact absurd hk (by unfold valid; decide)
  by_cases hx : g ≤ 2
  · have hy : k ≤ 2 := by omega
    simp only [flip, tri, if_pos hx, if_pos hy, ← h1 hx, ← h2 hy]
    split <;> omega
  · have h : g = k := by omega
    subst k
    simp only [flip, tri, if_neg hx]
    split <;> omega

def step3 (i j k : ℕ) : ℤ :=
  corner 3 (flip i) j - bonus (max 3 (label j)) (label k) (label (flip i))

lemma triangle_ok {i j k : ℕ} (hi : i < 21) (hj : j < 21) (hk : k < 21) :
    0 ≤ step3 i j k + step3 j k i + step3 k i j := by
  have h : ((List.range 21).all fun a => (List.range 21).all fun b =>
      (List.range 21).all fun c =>
        decide (0 ≤ step3 a b c + step3 b c a + step3 c a b)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    h _ (List.mem_range.mpr hi)) _ (List.mem_range.mpr hj)) _ (List.mem_range.mpr hk))

lemma triStep {a b c d e dn prev : ℕ}
    (hc : max 3 c = 3) (hb : valid b) (ha : valid a) (hd : valid d) (he : valid e)
    (hprev : tri b a = flip prev)
    {en : ℕ} (hdn : valid dn) (hen : valid en) (an : ℕ) :
    price a b c d e + pay (max 3 c) (max 3 d) b e dn an =
      step3 prev (tri d e) (tri dn en) := by
  simp only [step3, price, pay, hc, ite_true, ← hprev, (triLabel hb ha).2,
    (triLabel hd he).2, (triLabel hdn hen).2, sub_eq_add_neg]

-- The face code retains the exact size on every active face. All remaining
-- faces have zero corner charges and zero transfers.
lemma face_cases {m : ℕ} (hm : 3 ≤ m) (hb : m ≤ 104) :
    let f := max 3 (Vertex.code m 0)
    (m = 3 ∧ f = 3) ∨
    (m = f ∧ f ≠ 3 ∧ useFace f = true ∧ checkFace f = true) ∨
    (f ≠ 3 ∧ useFace f = false) := by
  have test : ((List.range 105).all fun i =>
      let j := max 3 (Vertex.code i 0)
      decide (i < 3 ∨ (i = 3 ∧ j = 3) ∨
        (i = j ∧ j ≠ 3 ∧ useFace j = true ∧ j ∈ [4,5,7,11,13,19,40,41]) ∨
        (j ≠ 3 ∧ useFace j = false))) = true := by decide +kernel
  have r := of_decide_eq_true (List.all_eq_true.mp test m (List.mem_range.mpr (Nat.lt_succ_of_le hb)))
  intro f
  change m < 3 ∨ (m = 3 ∧ f = 3) ∨
    (m = f ∧ f ≠ 3 ∧ useFace f = true ∧ f ∈ [4,5,7,11,13,19,40,41]) ∨
    (f ≠ 3 ∧ useFace f = false) at r
  rcases r with han | h | ⟨h,hf,hu,hs⟩ | h
  · omega
  · exact Or.inl h
  · refine Or.inr (Or.inl ⟨h,hf,hu,?_⟩)
    have aux : ∀ i ∈ [4,5,7,11,13,19,40,41], checkFace i = true := by
      intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact tested4
      · exact tested5
      · exact tested7
      · exact tested11
      · exact tested13
      · exact tested19
      · exact tested40
      · exact tested41
    exact aux f hs
  · exact Or.inr (Or.inr h)

lemma verified : cycles price pay := by
  intro m hm hb a b c d e ha hB _ hd he hc adjacent tr tl ca cb _ cd ce
  let f := max 3 (Vertex.code m 0)
  change ∀ i, max 3 (c i) = f at hc
  rcases face_cases hm hb with ⟨hm3, hf⟩ | ⟨hmf, hf, hu, hcheck⟩ | ⟨hf, hu⟩
  · subst m
    have h3 (i : ℕ) : max 3 (c i) = 3 := (hc i).trans hf
    have fl (i : ℕ) : tri (b (i+1)) (a (i+1)) = flip (tri (d i) (e i)) :=
      triFlip (hd i) (hB _) (adjacent i) (tr i) (tl i)
    have fl0 : tri (b 0) (a 0) = flip (tri (d 2) (e 2)) := by rw [← ca, ← cb]; exact fl 2
    have lt (i : ℕ) := (triLabel (hd i) (he i)).1
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [triStep (h3 0) (hB 0) (ha 0) (hd 0) (he 0) fl0 (hd 1) (he 1),
      triStep (h3 1) (hB 1) (ha 1) (hd 1) (he 1) (fl 0) (hd 2) (he 2),
      triStep (h3 2) (hB 2) (ha 2) (hd 2) (he 2) (fl 1) (hd 3) (he 3), cd, ce]
    exact triangle_ok (lt 2) (lt 0) (lt 1)
  · let x (i : ℕ) := side f (d i) (b i) (a i)
    let y (i : ℕ) := side f (b i) (d i) (e i)
    have ok (i : ℕ) : y i < width f ∧ x (i+1) < width f ∧
        edge f (y i) (x (i+1)) ≤ pay f (max 3 (d i)) (b i) (e i) (d (i+1)) (a (i+1)) :=
      edge_le hcheck (b i) (d (i+1)) (hd i) (he i) (hB _) (ha _) hf (adjacent i) (tr i) (tl i)
    have closed : x m = x 0 := by simp only [x, ca, cb, cd]
    have bound (i : ℕ) : x i < width f := by
      cases i with
      | zero =>
        have t := (ok (m-1)).2.1
        rw [Nat.sub_add_cancel (by omega : 1 ≤ m), closed] at t
        exact t
      | succ j => exact (ok j).2.1
    have pass : DP.check (width f) m (matrix f) = true := by
      have q : DP.check (width f) f (matrix f) = true := by
        simp only [checkFace, Bool.and_eq_true] at hcheck
        exact hcheck.2
      exact (congrArg (fun k => DP.check (width f) k (matrix f)) hmf).trans q
    apply (DP.good _ _ _ pass x bound closed).trans
    apply Finset.sum_le_sum
    intro i _
    change f ≠ 3 at hf
    change useFace f = true at hu
    simp only [price, hc, if_neg hf, if_pos hu]
    unfold matrix DP.mul
    rw [DP.tab_eq _ (bound i) (bound (i+1))]
    have h₁ := DP.through_le (raw (cornerData f)) (raw (edgeData f))
      (x i) (x (i+1)) (ok i).1
    have h₂ := (ok i).2.2
    change _ ≤ corner f (x i) (y i) + _
    unfold corner readCharge
    unfold edge readCharge at h₂
    omega
  · apply Finset.sum_nonneg
    intro i _
    change f ≠ 3 at hf
    change useFace f = false at hu
    simp only [price, hc, if_neg hf, hu, pay]
    simp [link, bonus, hu]
end Cert

namespace Map
variable (M : Map G)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/opg-what-is-the-largest-graph-of-positive-curvature.R2.H2.lean (via LTS Wiki)
-- Sum each face inequality once, using the boundary steps as the fiber.
lemma sumBoundary [DecidableRel G.Adj] (u : G.Dart → ℤ)
    (hu : ∀ d : G.Dart, 0 ≤ ∑ i ∈ Finset.range (M.f d), u ((M.p ^ i) d)) :
    0 ≤ ∑ d, u d := by
  classical
  let Q := Quotient (Equiv.Perm.SameCycle.setoid M.p)
  let q : G.Dart → Q := Quotient.mk _
  let : Finite Q := Finite.of_surjective q Quotient.mk_surjective
  let : Fintype Q := Fintype.ofFinite _
  rw [← Finset.sum_fiberwise Finset.univ q]
  refine Finset.sum_nonneg fun a _ => ?_
  obtain ⟨d, rfl⟩ := Quotient.mk_surjective a
  apply le_trans (hu d)
  apply le_of_eq
  refine Finset.sum_bij (fun i _ => (M.p ^ i) d) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    exact (show q d = q ((M.p ^ i) d) from
      Quotient.sound (sameCycle_iff_exists_nat_pow.mpr ⟨i, rfl⟩)).symm
  · exact fun _ hi _ hj => M.pinj d (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)
  · intro e he
    have ecy : M.p.SameCycle d e := Quotient.exact (Finset.mem_filter.mp he).2.symm
    obtain ⟨i, rfl⟩ := sameCycle_iff_exists_nat_pow.mp ecy
    refine ⟨i % M.f d, Finset.mem_range.mpr (Nat.mod_lt _ (by have := M.fmin d; omega)), ?_⟩
    have hh (l : ℕ) : (M.p ^ (M.f d * l)) d = d := by
      induction l with
      | zero => simp
      | succ l ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, M.pper, ih]
    conv_rhs => rw [← Nat.mod_add_div i (M.f d), pow_add, Equiv.Perm.mul_apply, hh]

-- Transfers across the two sides of each edge cancel in the full sum.
lemma discharge (fee flow : G.Dart → ℤ)
    (hv : ∀ d : G.Dart, 1000000 * M.k d.fst - 9580 ≥
      ∑ i ∈ Finset.range (M.deg d.fst), (fee ((M.r ^ i) d) : ℚ))
    (hs : ∀ d : G.Dart, flow d + flow d.symm = 0)
    (hp : ∀ d : G.Dart, 0 ≤
      ∑ i ∈ Finset.range (M.f d), (fee ((M.p ^ i) d) + flow ((M.p ^ i) d))) :
    n ≤ 208 := by
  classical
  let flip : Equiv.Perm G.Dart :=
    ⟨SimpleGraph.Dart.symm, SimpleGraph.Dart.symm, SimpleGraph.Dart.symm_involutive,
      SimpleGraph.Dart.symm_involutive⟩
  have hs' : (∑ d : G.Dart, flow d.symm) = ∑ d, flow d := Equiv.sum_comp flip flow
  have hz : ∑ d, (flow d + flow d.symm) = 0 :=
    Finset.sum_eq_zero fun d _ => hs d
  rw [Finset.sum_add_distrib, hs'] at hz
  have hp' := M.sumBoundary (fun d => fee d + flow d) hp
  rw [Finset.sum_add_distrib] at hp'
  have hn : 0 ≤ ∑ d, fee d := by omega
  have hq : 0 ≤ ∑ d, (fee d : ℚ) := by exact_mod_cast hn
  have hb : ∑ d, (fee d : ℚ) ≤ ∑ v, (1000000 * M.k v - 9580) := by
    rw [← Finset.sum_fiberwise Finset.univ (fun d : G.Dart => d.fst)]
    apply Finset.sum_le_sum
    intro v _
    obtain ⟨d,rfl⟩ := M.atVertex v
    rw [M.sumAt (fun d => (fee d : ℚ))]
    exact hv d
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, M.gb, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hb
  have u : (n : ℚ) < 209 := by linarith
  exact Nat.le_of_lt_succ (by exact_mod_cast u)

lemma pface (d : G.Dart) (i : ℕ) : M.f ((M.p ^ i) d) = M.f d := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ', Equiv.Perm.mul_apply, M.fp, ih]

lemma otherFace (d : G.Dart) : M.f (M.r d) = M.f d.symm := by
  have h := M.fp d.symm
  change M.f (M.r d.symm.symm) = _ at h
  rwa [SimpleGraph.Dart.symm_symm] at h

lemma prevAtNext (d : G.Dart) : M.r.symm (M.p d) = d.symm :=
  M.r.symm_apply_apply d.symm

-- On a triangle the opposite edge as seen from a corner is also
-- the edge just before the reversed dart at the next corner.
lemma acrossTri (d : G.Dart) (h : M.f (M.r d) = 3) :
    M.f (M.r (M.r (M.r d).symm)) = M.f (M.r.symm d.symm) := by
  have h₃ := M.pper d.symm
  rw [← M.otherFace, h] at h₃
  simp only [pow_succ', Equiv.Perm.mul_apply, pow_zero, Equiv.Perm.one_apply] at h₃
  have ha := congrArg M.r.symm h₃
  rw [M.prevAtNext] at ha
  have hd : M.p d.symm = M.r d := by
    change M.r d.symm.symm = M.r d
    rw [SimpleGraph.Dart.symm_symm]
  rw [hd] at ha
  exact (M.otherFace (M.p (M.r d))).trans (congrArg M.f ha)

lemma codeFacts {x t : ℕ} (hx : 3 ≤ x) (ht : t ≤ 2) :
    Cert.valid (Vertex.code x t) ∧
    max 3 (Vertex.code x t) = max 3 (Vertex.code x 0) ∧
    Cert.pr (Vertex.code x t) = Cert.pr (Vertex.code x 0) ∧
    (Vertex.code x t ≤ 2 → x = 3 ∧ Vertex.code x t = t) := by
  by_cases h : x = 3
  · subst x
    unfold Cert.valid
    interval_cases t <;> decide
  have hvalid : Cert.valid (Vertex.code x t) := by
    simp only [Cert.valid, List.mem_cons, List.not_mem_nil, or_false]
    unfold Vertex.code
    split_ifs <;> omega
  have he : Vertex.code x t = Vertex.code x 0 := by simp only [Vertex.code, if_neg h]
  refine ⟨hvalid, by rw [he], by rw [he], ?_⟩
  unfold Vertex.code
  split_ifs <;> omega

-- At a triangular corner record the class of the face across
-- the opposite edge. Elsewhere the class is ignored by the code.
noncomputable def cornerTag (d : G.Dart) : ℕ :=
  Cert.pr (Vertex.code (M.f (M.r (M.r d.symm))) 0)

lemma tagLE (d : G.Dart) : M.cornerTag d ≤ 2 := by
  unfold cornerTag Cert.pr
  split_ifs <;> decide

noncomputable def letter (d : G.Dart) : ℕ :=
  Vertex.code (M.f d) (M.cornerTag d)

lemma letterOK (d : G.Dart) : Cert.valid (M.letter d) :=
  (codeFacts (M.fmin d) (M.tagLE d)).1

lemma letterSize (d : G.Dart) : max 3 (M.letter d) = max 3 (Vertex.code (M.f d) 0) :=
  (codeFacts (M.fmin d) (M.tagLE d)).2.1

lemma nextSize (d : G.Dart) : max 3 (M.letter (M.r d)) = max 3 (M.letter d.symm) := by
  rw [M.letterSize, M.letterSize, M.otherFace]

lemma rightTag (d : G.Dart) (h : M.letter (M.r d) ≤ 2) :
    M.letter (M.r d) = Cert.pr (M.letter (M.r.symm d.symm)) := by
  obtain ⟨hx,ht⟩ := (codeFacts (M.fmin (M.r d)) (M.tagLE (M.r d))).2.2.2 h
  have hp := (codeFacts (M.fmin (M.r.symm d.symm)) (M.tagLE (M.r.symm d.symm))).2.2.1
  unfold letter
  rw [ht, hp, cornerTag, M.acrossTri d hx]

lemma leftTag (d : G.Dart) (h : M.letter d.symm ≤ 2) :
    M.letter d.symm = Cert.pr (M.letter (M.r (M.r d))) := by
  have ht := ((codeFacts (M.fmin d.symm) (M.tagLE d.symm)).2.2.2 h).2
  have hp := (codeFacts (M.fmin (M.r (M.r d))) (M.tagLE (M.r (M.r d)))).2.2.1
  unfold letter
  rw [ht, hp, cornerTag, SimpleGraph.Dart.symm_symm]

noncomputable def cornerFee (price : Vertex.Price) (d : G.Dart) : ℤ :=
  price (M.letter (M.r.symm (M.r.symm d))) (M.letter (M.r.symm d)) (M.letter d)
    (M.letter (M.r d)) (M.letter (M.r (M.r d)))

noncomputable def transfer (pay : Cert.Transfer) (d : G.Dart) : ℤ :=
  pay (max 3 (M.letter d)) (max 3 (M.letter d.symm))
    (M.letter (M.r.symm d)) (M.letter (M.r (M.r d)))
    (M.letter (M.r (M.r d.symm))) (M.letter (M.r.symm d.symm))

lemma transferZero (pay : Cert.Transfer) (hcan : Cert.cancels pay) (d : G.Dart) :
    M.transfer pay d + M.transfer pay d.symm = 0 := by
  unfold transfer
  rw [SimpleGraph.Dart.symm_symm]
  exact hcan _ _ _ _ _ _

lemma faceCost (hf : ∀ d, M.f d ≤ 104) (price : Vertex.Price) (pay : Cert.Transfer)
    (hcyc : Cert.cycles price pay) (x : G.Dart) :
    0 ≤ ∑ i ∈ Finset.range (M.f x),
      (M.cornerFee price ((M.p ^ i) x) + M.transfer pay ((M.p ^ i) x)) := by
  let t := fun i : ℕ => (M.p ^ i) x
  let a := fun i => M.letter (M.r.symm (M.r.symm (t i)))
  let b := fun i => M.letter (M.r.symm (t i))
  let c := fun i => M.letter (t i)
  let d := fun i => M.letter (M.r (t i))
  let e := fun i => M.letter (M.r (M.r (t i)))
  have last : t (M.f x) = t 0 := by simp only [t, M.pper, pow_zero, Equiv.Perm.one_apply]
  have step (i : ℕ) : t (i+1) = M.p (t i) := by
    simp only [t, pow_succ', Equiv.Perm.mul_apply]
  have mid (i : ℕ) : max 3 (c i) = max 3 (Vertex.code (M.f x) 0) := by
    simp only [c, t, M.letterSize, M.pface]
  have adjacent (i : ℕ) : max 3 (d i) = max 3 (b (i+1)) := by
    simp only [d, b, step, M.prevAtNext, M.nextSize]
  have right (i : ℕ) : d i ≤ 2 → d i = Cert.pr (a (i+1)) := by
    simp only [a, d, step, M.prevAtNext]
    exact M.rightTag (t i)
  have left (i : ℕ) : b (i+1) ≤ 2 → b (i+1) = Cert.pr (e i) := by
    simp only [b, e, step, M.prevAtNext]
    exact M.leftTag (t i)
  have h := hcyc (M.f x) (M.fmin x) (hf x) a b c d e
    (fun i => M.letterOK _) (fun i => M.letterOK _) (fun i => M.letterOK _)
    (fun i => M.letterOK _) (fun i => M.letterOK _) mid adjacent right left
    (by simp only [a, last]) (by simp only [b, last]) (by simp only [c, last])
    (by simp only [d, last]) (by simp only [e, last])
  apply h.trans
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro i _
  simp only [a, b, c, d, e, step, M.prevAtNext, M.nextSize]
  rfl

lemma finish (hf : ∀ d, M.f d ≤ 104) (price : Vertex.Price) (pay : Cert.Transfer)
    (hcost : Vertex.check price = true) (hcan : Cert.cancels pay)
    (hcyc : Cert.cycles price pay) : n ≤ 208 :=
  M.discharge (M.cornerFee price) (M.transfer pay)
    (Vertex.cost M hf M.cornerTag M.tagLE price hcost)
    (M.transferZero pay hcan) (M.faceCost hf price pay hcyc)

end Map

end PCC

theorem OMA.solution : OMA.R_opg_what_is_the_largest_graph_of_positive_curvature_R1.H2 := by
  intro n G hp
  obtain ⟨r, hr, he, hf, hk⟩ := hp.2.2.2
  let M : PCC.Map G := ⟨hp, r, hr, he, hf, hk⟩
  exact M.finish (PCC.noBig M) PCC.Cert.price PCC.Cert.pay PCC.Cert.vc
    PCC.Cert.pay_ok PCC.Cert.verified
