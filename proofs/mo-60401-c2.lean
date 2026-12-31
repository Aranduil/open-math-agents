import OMAStatements.S_mo_60401_c2
import Mathlib

namespace LCProof

open OMA.S_mo_60401_c2

variable {n : ℕ}

lemma adj_lc (k : Fin n) (G : SimpleGraph (Fin n)) (x y : Fin n) :
    (lc k G).Adj x y ↔ x ≠ y ∧ Xor (G.Adj x y) (G.Adj x k ∧ G.Adj y k) := Iff.rfl

@[simp] lemma lcPerm_apply (k : Fin n) (G : SimpleGraph (Fin n)) : lcPerm k G = lc k G := rfl

lemma lcPerm_mul_self (k : Fin n) : lcPerm k * lcPerm k = 1 := by
  ext1 G
  exact (lcPerm k).left_inv G

/-! ### The local states -/

/-- The truth value of a proposition. -/
noncomputable def bit (p : Prop) : Bool := @decide p (Classical.propDecidable p)

/-- The adjacencies between `i`, `j` and a third vertex `y`. -/
noncomputable def st3 (i j y : Fin n) (G : SimpleGraph (Fin n)) : Bool × Bool × Bool :=
  (bit (G.Adj i j), bit (G.Adj y i), bit (G.Adj y j))

def T1 (s : Bool × Bool × Bool) : Bool × Bool × Bool := (s.1, s.2.1, xor s.2.2 (s.2.1 && s.1))
def T2 (s : Bool × Bool × Bool) : Bool × Bool × Bool := (s.1, xor s.2.1 (s.2.2 && s.1), s.2.2)

lemma st3_lc1 {i j y : Fin n} (hij : i ≠ j) (hi : y ≠ i) (hj : y ≠ j) (G : SimpleGraph (Fin n)) :
    st3 i j y (lc i G) = T1 (st3 i j y G) := by
  have h1 := G.adj_comm j i
  by_cases a : G.Adj i j <;> by_cases b : G.Adj y i <;> by_cases c : G.Adj y j <;>
    simp [bit, st3, T1, adj_lc, hij, hi, hj, h1, a, b, c, Xor]

lemma st3_lc2 {i j y : Fin n} (hij : i ≠ j) (hi : y ≠ i) (hj : y ≠ j) (G : SimpleGraph (Fin n)) :
    st3 i j y (lc j G) = T2 (st3 i j y G) := by
  have h1 := G.adj_comm j i
  by_cases a : G.Adj i j <;> by_cases b : G.Adj y i <;> by_cases c : G.Adj y j <;>
    simp [bit, st3, T2, adj_lc, hij, hi, hj, h1, a, b, c, Xor]

lemma st3_pow {i j y : Fin n} (hij : i ≠ j) (hi : y ≠ i) (hj : y ≠ j) (m : ℕ)
    (G : SimpleGraph (Fin n)) :
    st3 i j y (((lcPerm i * lcPerm j) ^ m) G) = (T1 ∘ T2)^[m] (st3 i j y G) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ', Function.iterate_succ_apply', ← ih]
    simp only [Equiv.Perm.mul_apply, lcPerm_apply, Function.comp]
    rw [st3_lc1 hij hi hj, st3_lc2 hij hi hj]

/-- The adjacency of `x`, `y` with the states of both. -/
noncomputable def st6 (i j x y : Fin n) (G : SimpleGraph (Fin n)) :
    Bool × (Bool × Bool × Bool) × (Bool × Bool × Bool) :=
  (bit (G.Adj x y), st3 i j x G, st3 i j y G)

abbrev S6 := Bool × (Bool × Bool × Bool) × (Bool × Bool × Bool)
def U1 (s : S6) : S6 := (xor s.1 ((s.2.1).2.1 && (s.2.2).2.1), T1 s.2.1, T1 s.2.2)
def U2 (s : S6) : S6 := (xor s.1 ((s.2.1).2.2 && (s.2.2).2.2), T2 s.2.1, T2 s.2.2)

lemma st6_lc1 {i j x y : Fin n} (hij : i ≠ j) (hxi : x ≠ i) (hxj : x ≠ j) (hi : y ≠ i) (hj : y ≠ j)
    (hxy : x ≠ y) (G : SimpleGraph (Fin n)) : st6 i j x y (lc i G) = U1 (st6 i j x y G) := by
  unfold st6 U1
  rw [st3_lc1 hij hxi hxj, st3_lc1 hij hi hj]
  by_cases a : G.Adj x y <;> by_cases b : G.Adj x i <;> by_cases c : G.Adj y i <;>
    simp [bit, st3, adj_lc, hxy, a, b, c, Xor]

lemma st6_lc2 {i j x y : Fin n} (hij : i ≠ j) (hxi : x ≠ i) (hxj : x ≠ j) (hi : y ≠ i) (hj : y ≠ j)
    (hxy : x ≠ y) (G : SimpleGraph (Fin n)) : st6 i j x y (lc j G) = U2 (st6 i j x y G) := by
  unfold st6 U2
  rw [st3_lc2 hij hxi hxj, st3_lc2 hij hi hj]
  by_cases a : G.Adj x y <;> by_cases b : G.Adj x j <;> by_cases c : G.Adj y j <;>
    simp [bit, st3, adj_lc, hxy, a, b, c, Xor]

lemma st6_pow {i j x y : Fin n} (hij : i ≠ j) (hxi : x ≠ i) (hxj : x ≠ j) (hi : y ≠ i) (hj : y ≠ j)
    (hxy : x ≠ y) (m : ℕ) (G : SimpleGraph (Fin n)) :
    st6 i j x y (((lcPerm i * lcPerm j) ^ m) G) = (U1 ∘ U2)^[m] (st6 i j x y G) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ', Function.iterate_succ_apply', ← ih]
    simp only [Equiv.Perm.mul_apply, lcPerm_apply, Function.comp]
    rw [st6_lc1 hij hxi hxj hi hj hxy, st6_lc2 hij hxi hxj hi hj hxy]

lemma T_cube : ∀ s, (T1 ∘ T2)^[3] s = s := by decide
lemma T_six : ∀ s, (T1 ∘ T2)^[6] s = s := by decide
lemma U_six : ∀ s, (U1 ∘ U2)^[6] s = s := by
  rintro ⟨a, ⟨b, c, d⟩, ⟨e, f, g⟩⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> cases g <;> rfl

/-- If a power fixes all local states it is trivial. -/
lemma pow_eq_one_of {i j : Fin n} (hij : i ≠ j) (hn : 3 ≤ n) (m : ℕ)
    (h3 : ∀ s, (T1 ∘ T2)^[m] s = s)
    (h6 : ∀ x y : Fin n, x ≠ i → x ≠ j → y ≠ i → y ≠ j → x ≠ y → ∀ s, (U1 ∘ U2)^[m] s = s) :
    (lcPerm i * lcPerm j) ^ m = 1 := by
  ext1 G
  set H := ((lcPerm i * lcPerm j) ^ m) G with hH
  have key : ∀ y, y ≠ i → y ≠ j →
      ((H.Adj i j ↔ G.Adj i j) ∧ (H.Adj y i ↔ G.Adj y i) ∧ (H.Adj y j ↔ G.Adj y j)) := by
    intro y hi hj
    have := st3_pow hij hi hj m G
    rw [h3, ← hH] at this
    simpa [bit, st3] using this
  have hv : ∃ y : Fin n, y ≠ i ∧ y ≠ j := by
    have : ({i, j} : Finset (Fin n)).card < Fintype.card (Fin n) := by
      rw [Fintype.card_fin]; exact lt_of_le_of_lt Finset.card_le_two (by omega)
    obtain ⟨y, hy⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := ({i, j} : Finset (Fin n))) (t := Finset.univ) (by simpa using this)
    exact ⟨y, by simpa using hy⟩
  obtain ⟨z, hzi, hzj⟩ := hv
  have h0 := (key z hzi hzj).1
  change H = G
  ext x y
  by_cases hxy : x = y
  · subst hxy; simp
  by_cases hxi : x = i
  · subst hxi
    by_cases hyj : y = j
    · subst hyj; exact h0
    · rw [H.adj_comm, G.adj_comm]; exact (key y (Ne.symm hxy) hyj).2.1
  by_cases hxj : x = j
  · subst hxj
    by_cases hyi : y = i
    · subst hyi; rw [H.adj_comm, G.adj_comm]; exact h0
    · rw [H.adj_comm, G.adj_comm]; exact (key y hyi (Ne.symm hxy)).2.2
  by_cases hyi : y = i
  · subst hyi; exact (key x hxi hxj).2.1
  by_cases hyj : y = j
  · subst hyj; exact (key x hxi hxj).2.2
  have := st6_pow hij hxi hxj hyi hyj hxy m G
  rw [h6 x y hxi hxj hyi hyj hxy, ← hH] at this
  have := congrArg Prod.fst this
  simpa [bit, st6] using this

lemma exists_third (hn : 3 ≤ n) (i j : Fin n) : ∃ y : Fin n, y ≠ i ∧ y ≠ j := by
  have : ({i, j} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_univ, Fintype.card_fin]; exact lt_of_le_of_lt Finset.card_le_two (by omega)
  obtain ⟨y, hy⟩ := Finset.exists_mem_notMem_of_card_lt_card this
  exact ⟨y, by simpa using hy⟩

lemma exists_fourth (hn : 4 ≤ n) (i j x : Fin n) : ∃ y : Fin n, y ≠ i ∧ y ≠ j ∧ y ≠ x := by
  have : ({i, j, x} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_univ, Fintype.card_fin]; exact lt_of_le_of_lt Finset.card_le_three (by omega)
  obtain ⟨y, hy⟩ := Finset.exists_mem_notMem_of_card_lt_card this
  exact ⟨y, by simpa using hy⟩

lemma pow_two_ne {i j : Fin n} (hij : i ≠ j) (hn : 3 ≤ n) : (lcPerm i * lcPerm j) ^ 2 ≠ 1 := by
  obtain ⟨y, hi, hj⟩ := exists_third hn i j
  intro h
  have := st3_pow hij hi hj 2 (SimpleGraph.fromEdgeSet {s(i, j), s(y, i)})
  rw [h] at this
  have e : st3 i j y (SimpleGraph.fromEdgeSet {s(i, j), s(y, i)}) = (true, true, false) := by
    simp [bit, st3, hij, hi, hj, hij.symm]
  rw [Equiv.Perm.one_apply, e] at this
  exact absurd this (by decide)

lemma pow_three_ne {i j : Fin n} (hij : i ≠ j) (hn : 4 ≤ n) : (lcPerm i * lcPerm j) ^ 3 ≠ 1 := by
  obtain ⟨x, hxi, hxj⟩ := exists_third (by omega) i j
  obtain ⟨y, hi, hj, hyx⟩ := exists_fourth hn i j x
  intro h
  have := st6_pow hij hxi hxj hi hj hyx.symm 3 (SimpleGraph.fromEdgeSet {s(x, i), s(y, i)})
  rw [h] at this
  have e : st6 i j x y (SimpleGraph.fromEdgeSet {s(x, i), s(y, i)}) =
      (false, (false, true, false), (false, true, false)) := by
    simp [bit, st6, st3, hij, hi, hj, hij.symm, hxi, hxj, hyx, hyx.symm, hxi.symm, hi.symm, hj.symm,
      hxj.symm]
  rw [Equiv.Perm.one_apply, e] at this
  exact absurd this (by decide)

lemma order_pair (hn : 3 ≤ n) {i j : Fin n} (hij : i ≠ j) :
    orderOf (lcPerm i * lcPerm j) = if n = 3 then 3 else 6 := by
  have h2 := pow_two_ne hij hn
  split_ifs with h
  · subst h
    have : (lcPerm i * lcPerm j) ^ 3 = 1 := by
      refine pow_eq_one_of hij hn 3 T_cube ?_
      intro x y h1 h2 h3 h4 h5
      exfalso
      omega
    refine orderOf_eq_prime this ?_
    intro h'
    rw [h'] at h2
    simp at h2
  · have h6 : (lcPerm i * lcPerm j) ^ 6 = 1 :=
      pow_eq_one_of hij hn 6 T_six (fun _ _ _ _ _ _ _ => U_six)
    have h3 := pow_three_ne hij (by omega)
    refine orderOf_eq_of_pow_and_pow_div_prime (by norm_num) h6 ?_
    intro p hp hd
    have : p ∈ Nat.primeFactors 6 := Nat.mem_primeFactors.2 ⟨hp, hd, by norm_num⟩
    have h' : Nat.primeFactors 6 = {2, 3} := by
      rw [show 6 = 2 * 3 by rfl, Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.Prime.primeFactors Nat.prime_two, Nat.Prime.primeFactors Nat.prime_three]
      rfl
    rw [h'] at this
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl
    · simpa using h3
    · simpa using h2

lemma lcPerm_ne_one (hn : 3 ≤ n) (i : Fin n) : lcPerm i ≠ 1 := by
  obtain ⟨j, hj, -⟩ := exists_third hn i i
  intro h
  apply pow_two_ne hj.symm hn
  rw [h, one_mul, pow_two, lcPerm_mul_self]

lemma order_single (hn : 3 ≤ n) (i : Fin n) : orderOf (lcPerm i) = 2 :=
  orderOf_eq_prime (by rw [pow_two, lcPerm_mul_self]) (lcPerm_ne_one hn i)

/-! ### An infinite group with three involutions whose products have order three -/

def r0 : Equiv.Perm (ℤ × ℤ × ℤ) where
  toFun p := (p.2.2 + 1, p.2.1, p.1 - 1)
  invFun p := (p.2.2 + 1, p.2.1, p.1 - 1)
  left_inv p := by simp
  right_inv p := by simp

def r1 : Equiv.Perm (ℤ × ℤ × ℤ) where
  toFun p := (p.2.1, p.1, p.2.2)
  invFun p := (p.2.1, p.1, p.2.2)
  left_inv p := by simp
  right_inv p := by simp

def r2 : Equiv.Perm (ℤ × ℤ × ℤ) where
  toFun p := (p.1, p.2.2, p.2.1)
  invFun p := (p.1, p.2.2, p.2.1)
  left_inv p := by simp
  right_inv p := by simp

def refl (k : ℕ) : Equiv.Perm (ℤ × ℤ × ℤ) := if k = 0 then r1 else if k = 1 then r2 else r0

lemma refl_sq (k : ℕ) : refl k * refl k = 1 := by
  unfold refl
  split_ifs <;> ext p <;> simp [r0, r1, r2]

lemma refl_cube (k l : ℕ) : (refl k * refl l) ^ 3 = 1 := by
  unfold refl
  split_ifs <;> ext p <;> simp [r0, r1, r2, pow_succ]

lemma trans_pow (m : ℕ) : ((refl 2 * (refl 0 * refl 1 * refl 0)) ^ m) (0, 0, 0) =
    ((m : ℤ), 0, -(m : ℤ)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih]
    simp [refl, r0, r1, r2]
    ring

/-- A Coxeter system on at least three generators in which all off-diagonal exponents are divisible
by three has an infinite group. -/
lemma infinite_of {W : Type*} [Group W] {M : CoxeterMatrix (Fin n)} (cs : CoxeterSystem M W)
    (hn : 3 ≤ n) (h : ∀ i j, i ≠ j → 3 ∣ M i j) : Infinite W := by
  have hl : M.IsLiftable (fun i : Fin n => refl i.val) := by
    intro i j
    by_cases hij : i = j
    · subst hij; simp [refl_sq]
    · obtain ⟨c, hc⟩ := h i j hij
      rw [hc, pow_mul, refl_cube, one_pow]
  let f : W →* Equiv.Perm (ℤ × ℤ × ℤ) := cs.lift ⟨_, hl⟩
  have hf : ∀ i, f (cs.simple i) = refl i.val := fun i => cs.lift_apply_simple hl i
  let a := cs.simple ⟨0, by omega⟩
  let b := cs.simple ⟨1, by omega⟩
  let c := cs.simple ⟨2, by omega⟩
  refine Infinite.of_injective (fun m : ℕ => (c * (a * b * a)) ^ m) ?_
  intro m m' he
  have := congrArg (fun w => f w (0, 0, 0)) he
  simp only [map_pow, map_mul, a, b, c, hf, trans_pow] at this
  simpa using this

/-! ### Three vertices -/

lemma ext3 {G H : SimpleGraph (Fin 3)} (h1 : G.Adj 0 1 ↔ H.Adj 0 1) (h2 : G.Adj 0 2 ↔ H.Adj 0 2)
    (h3 : G.Adj 1 2 ↔ H.Adj 1 2) : G = H := by
  ext x y
  have := G.adj_comm 1 0
  have := H.adj_comm 1 0
  have := G.adj_comm 2 0
  have := H.adj_comm 2 0
  have := G.adj_comm 2 1
  have := H.adj_comm 2 1
  fin_cases x <;> fin_cases y <;> simp_all

/-- The four graphs with at least two edges: the triangle (`a = 0`) and the star with centre `k`
(`a = k + 1`). -/
def emb (a : Fin 4) : SimpleGraph (Fin 3) where
  Adj x y := x ≠ y ∧ (a = 0 ∨ a = x.succ ∨ a = y.succ)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp_right Or.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma emb_inj : Function.Injective emb := by
  have key : ∀ a b : Fin 4, (∀ x y : Fin 3, (x ≠ y ∧ (a = 0 ∨ a = x.succ ∨ a = y.succ)) ↔
      (x ≠ y ∧ (b = 0 ∨ b = x.succ ∨ b = y.succ))) → a = b := by decide
  intro a b h
  exact key a b fun x y => iff_of_eq (congrArg (fun G => G.Adj x y) h)

lemma lc_emb (k : Fin 3) (a : Fin 4) : lc k (emb a) = emb (Equiv.swap 0 k.succ a) := by
  ext x y
  rw [adj_lc]
  simp only [emb, Xor]
  fin_cases k <;> fin_cases a <;> revert x y <;> decide

lemma lc_not_emb (k : Fin 3) (G : SimpleGraph (Fin 3)) (h : G ∉ Set.range emb) : lc k G = G := by
  have t : ∀ a, G ≠ emb a := fun a e => h ⟨a, e.symm⟩
  have h1 := G.adj_comm 1 0
  have h2 := G.adj_comm 2 0
  have h3 := G.adj_comm 2 1
  by_cases a : G.Adj 0 1 <;> by_cases b : G.Adj 0 2 <;> by_cases c : G.Adj 1 2
  · exact absurd (ext3 (by simp [a, emb]) (by simp [b, emb]) (by simp [c, emb])) (t 0)
  · exact absurd (ext3 (by simp [a, emb]) (by simp [b, emb]) (by simp [c, emb]; try decide)) (t 1)
  · exact absurd (ext3 (by simp [a, emb]) (by simp [b, emb]; try decide) (by simp [c, emb])) (t 2)
  · fin_cases k <;> apply ext3 <;> simp [a, b, c, h1, h2, h3, adj_lc, Xor]
  · exact absurd (ext3 (by simp [a, emb]; try decide) (by simp [b, emb]) (by simp [c, emb])) (t 3)
  · fin_cases k <;> apply ext3 <;> simp [a, b, c, h1, h2, h3, adj_lc, Xor]
  · fin_cases k <;> apply ext3 <;> simp [a, b, c, h1, h2, h3, adj_lc, Xor]
  · fin_cases k <;> apply ext3 <;> simp [a, b, c, h1, h2, h3, adj_lc, Xor]

lemma lcPerm_three (k : Fin 3) :
    lcPerm k = Equiv.Perm.viaEmbeddingHom ⟨emb, emb_inj⟩ (Equiv.swap 0 k.succ) := by
  ext1 G
  rw [Equiv.Perm.viaEmbeddingHom_apply]
  by_cases h : G ∈ Set.range emb
  · obtain ⟨a, rfl⟩ := h
    exact (lc_emb k a).trans
      (Equiv.Perm.viaEmbedding_apply (Equiv.swap 0 k.succ) ⟨emb, emb_inj⟩ a).symm
  · rw [Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ h]
    exact lc_not_emb k G h

lemma closure_star_swaps :
    Subgroup.closure (Set.range fun k : Fin 3 => Equiv.swap (0 : Fin 4) k.succ) = ⊤ := by
  rw [eq_top_iff, ← Equiv.Perm.closure_isSwap, Subgroup.closure_le]
  have h0 : ∀ a : Fin 4, Equiv.swap 0 a ∈
      Subgroup.closure (Set.range fun k : Fin 3 => Equiv.swap (0 : Fin 4) k.succ) := by
    intro a
    refine Fin.cases ?_ (fun k => Subgroup.subset_closure ⟨k, rfl⟩) a
    rw [Equiv.swap_self]; exact Subgroup.one_mem _
  rintro _ ⟨a, b, hab, rfl⟩
  have : ∀ a b : Fin 4, a ≠ b → Equiv.swap a b = Equiv.swap 0 a * Equiv.swap 0 b * Equiv.swap 0 a ∨
      Equiv.swap a b = Equiv.swap 0 a ∨ Equiv.swap a b = Equiv.swap 0 b := by decide
  rcases this a b hab with e | e | e <;> rw [e]
  · exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (h0 a) (h0 b)) (h0 a)
  · exact h0 a
  · exact h0 b

lemma three_equiv : Nonempty (lcGroup 3 ≃* Equiv.Perm (Fin 4)) := by
  have : lcGroup 3 = Subgroup.map (Equiv.Perm.viaEmbeddingHom ⟨emb, emb_inj⟩) ⊤ := by
    rw [← closure_star_swaps, MonoidHom.map_closure, ← Set.range_comp, lcGroup]
    congr 2
    funext k
    exact lcPerm_three k
  rw [this]
  exact ⟨((Subgroup.equivMapOfInjective ⊤ _
    (Equiv.Perm.viaEmbeddingHom_injective _)).symm.trans Subgroup.topEquiv)⟩

/-! ### Assembly -/

lemma small (hn : n ≤ 2) : lcGroup n = ⊥ := by
  rw [lcGroup, Subgroup.closure_eq_bot_iff]
  rintro _ ⟨k, rfl⟩
  rw [Set.mem_singleton_iff]
  ext1 G
  change lc k G = G
  ext x y
  rw [adj_lc]
  have h1 : G.Adj x y → x ≠ y := fun h => h.ne
  have h2 : G.Adj x k → x ≠ k := fun h => h.ne
  have h3 : G.Adj y k → y ≠ k := fun h => h.ne
  have h4 : x = y ∨ x = k ∨ y = k := by omega
  unfold Xor
  tauto

lemma gen_pow {i j : Fin n} (m : ℕ) (h : (lcPerm i * lcPerm j) ^ m = 1) :
    (lcGen i * lcGen j) ^ m = 1 := Subtype.ext h

lemma closure_gen : Subgroup.closure (Set.range (lcGen (n := n))) = ⊤ := by
  have := Subgroup.closure_closure_coe_preimage (k := Set.range (lcPerm (n := n)))
  refine Eq.trans (congrArg Subgroup.closure (Set.ext fun x => ⟨?_, ?_⟩)) this
  · rintro ⟨k, rfl⟩; exact ⟨k, rfl⟩
  · rintro ⟨k, hk⟩; exact ⟨k, Subtype.ext hk⟩

def cox (n : ℕ) : CoxeterMatrix (Fin n) where
  M := fun i j => if i = j then 1 else if n = 3 then 3 else 6
  isSymm := by
    ext i j
    change (if j = i then 1 else _) = if i = j then 1 else _
    simp only [eq_comm (a := j) (b := i)]
  diagonal i := by simp
  off_diagonal i j h := by rw [if_neg h]; split_ifs <;> norm_num

lemma cox_apply (hn : 3 ≤ n) (i j : Fin n) : cox n i j = orderOf (lcPerm i * lcPerm j) := by
  change (if i = j then 1 else if n = 3 then 3 else 6) = _
  by_cases h : i = j
  · subst h; simp [lcPerm_mul_self]
  · rw [if_neg h, order_pair hn h]

lemma three_dvd (hn : 3 ≤ n) {i j : Fin n} (h : i ≠ j) : 3 ∣ orderOf (lcPerm i * lcPerm j) := by
  rw [order_pair hn h]; split_ifs <;> norm_num

lemma no_system (hn : 3 ≤ n) (M : CoxeterMatrix (Fin n)) (cs : CoxeterSystem M (lcGroup n))
    (h : ∀ i, cs.simple i = lcGen i) : False := by
  have : Infinite (lcGroup n) := by
    refine infinite_of cs hn fun i j hij => (three_dvd hn hij).trans ?_
    apply orderOf_dvd_of_pow_eq_one
    have := cs.simple_mul_simple_pow i j
    rw [h, h] at this
    exact congrArg Subtype.val this
  exact not_finite (lcGroup n)

lemma quotient (hn : 3 ≤ n) : ∃ M : CoxeterMatrix (Fin n),
    (∀ i j : Fin n, M i j = orderOf (lcPerm i * lcPerm j)) ∧ Infinite M.Group ∧
      ∃ f : M.Group →* lcGroup n, (∀ i : Fin n, f (M.simple i) = lcGen i) ∧
        Function.Surjective f ∧ ¬ Function.Injective f := by
  have hM := cox_apply hn
  have hinf : Infinite (cox n).Group := infinite_of (cox n).toCoxeterSystem hn
    fun i j hij => by rw [hM]; exact three_dvd hn hij
  have hl : (cox n).IsLiftable (lcGen (n := n)) := by
    intro i j
    apply gen_pow
    rw [hM, pow_orderOf_eq_one]
  refine ⟨cox n, hM, hinf, (cox n).toCoxeterSystem.lift ⟨_, hl⟩, ?_, ?_, ?_⟩
  · intro i
    rw [← CoxeterMatrix.toCoxeterSystem_simple]
    exact (cox n).toCoxeterSystem.lift_apply_simple hl i
  · rw [← MonoidHom.range_eq_top, eq_top_iff, ← closure_gen, Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨_, (cox n).toCoxeterSystem.lift_apply_simple hl i⟩
  · intro hi
    have := Finite.of_injective _ hi
    exact not_finite (cox n).Group

end LCProof

theorem OMA.solution : type_of% @OMA.S_mo_60401_c2.main :=
  ⟨fun _ hn => LCProof.small hn, fun _ hn => ⟨LCProof.order_single hn,
    fun _ _ hij => LCProof.order_pair hn hij,
    fun ⟨M, cs, h⟩ => LCProof.no_system hn M cs h, inferInstance, LCProof.quotient hn⟩,
    LCProof.three_equiv⟩
