import OMAReductions.R_efx_pareto_optimal_allocation_three_types_of_goods_R1_H3_R1_H2_R1

-- Proof of efx-pareto-optimal-allocation-three-types-of-goods.R1.H3.R1.H2.R1.H1
-- Credit: @GusEllerm
-- Original pure-integer Dirichlet simultaneous approximation (pigeonhole) proof.

open Finset in
theorem OMA.solution :
    OMA.R_efx_pareto_optimal_allocation_three_types_of_goods_R1_H3_R1_H2_R1.H1 := by
  intro T _ _ n d m w hm hms k hk
  set q := k + 4 with hq
  set B := d + k * 3 * (5 * d) + 2 with hB
  have hn : 0 < n := by omega
  let N : T → ℕ := fun t => #{a | w a = t}
  let val : T ⊕ Fin 3 → ℕ := Sum.elim N m
  have hN : ∀ U, ∑ t ∈ U, N t = #{a | w a ∈ U} := fun U => sum_card_fiberwise_eq_card_filter _ _ _
  obtain ⟨i, j, hij, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun (a : Fin (q^(k+3)+1)) x => (⟨a*val x%n*q/n, Nat.div_lt_of_lt_mul
      (Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ hn) (by omega))⟩ : Fin q))
    (by simp [k])
  wlog h : i < j generalizing i j
  · exact this j i hij.symm he.symm (by omega)
  obtain ⟨Q, hQ⟩ := Nat.exists_eq_add_of_le h.le
  have hb : ∀ x, i*val x%n*q/n = (i+Q)*val x%n*q/n := fun x => hQ ▸ congrArg Fin.val (congrFun he x)
  have hj := j.isLt
  have hQ0 : (i:ℕ) < j := h
  have hjn : i+Q < n := (show i+Q ≤ q^(k+3)+1 by omega).trans_lt <| lt_of_le_of_lt
    ((Nat.le_mul_of_pos_left _ (by omega : 0 < B)).trans (Nat.le_mul_of_pos_left _ (by omega : 0 < q))) hk
  have hQB : q*Q*B < n := lt_of_le_of_lt (by rw [mul_assoc, mul_comm Q]; gcongr; omega) hk
  let g : ℕ → ℕ := fun x => (i+Q)*x/n - i*x/n
  have hg : ∀ x, g x ≤ x := fun x => (Nat.sub_le _ _).trans (Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ hjn.le))
  have happ : ∀ x, |(q:ℤ)*(Q*val x - g (val x)*n)| < n := by
    intro x
    have h1 := Nat.div_add_mod (i*val x%n*q) n
    have h2 := Nat.div_add_mod ((i+Q)*val x%n*q) n
    rw [hb] at h1
    have h3 := Nat.mod_lt (i*val x%n*q) hn
    have h4 := Nat.mod_lt ((i+Q)*val x%n*q) hn
    have e : (q:ℤ)*(Q*val x - g (val x)*n) = ((i+Q)*val x%n*q : ℕ) - (i*val x%n*q : ℕ) := by
      have : i*val x/n ≤ (i+Q)*val x/n := by gcongr; omega
      push_cast [g, this, Int.emod_def]; ring
    rw [e, abs_lt]; omega
  have hE : ∀ {α : Type} (S : Finset α) (f : α → T ⊕ Fin 3),
      |(q:ℤ)*(Q*(∑ a ∈ S, val (f a) : ℕ) - (∑ a ∈ S, g (val (f a)) : ℕ)*n)| ≤ #S*n := by
    intro α S f
    push_cast
    rw [mul_sum, sum_mul, ← sum_sub_distrib, mul_sum]
    exact (abs_sum_le_sum_abs _ _).trans <| (sum_le_card_nsmul _ _ _ fun a _ => (happ (f a)).le).trans_eq (nsmul_eq_mul _ _)
  have key : ∀ {α : Type} [Fintype α] (f : α → T ⊕ Fin 3) (e : ℕ), ∑ a, val (f a) = n + e →
      Fintype.card α < q → e ≤ B → ∑ a, g (val (f a)) = Q := by
    intro α _ f e hf hα he
    have h1 := abs_le.mp (hE univ f)
    rw [hf, card_univ, Nat.cast_add n] at h1
    have h2 : (q:ℤ)*Q*e < n := by exact_mod_cast (Nat.mul_le_mul_left _ he).trans_lt hQB
    have h3 : (Fintype.card α + 1 : ℤ)*n ≤ q*n := by gcongr; omega
    have h4 : (0:ℤ) ≤ q*Q*e := by positivity
    have := (mul_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd (dvd_mul_right ((q:ℤ)*n) (Q - (∑ a, g (val (f a)) : ℕ)))
      (abs_lt.mpr ⟨by linarith, by linarith⟩))).resolve_left (mul_ne_zero (by omega) (by omega))
    omega
  have hr := key Sum.inl 0 (by simp [val, hN]) (show k < q by omega) (Nat.zero_le _)
  have hs := key Sum.inr d hms (show 3 < q by omega) (by omega)
  choose P hP hPc using fun t => exists_subset_card_eq (hg (N t))
  let R : Finset (Fin n) := {a | a ∈ P (w a)}
  have hR : ∀ U, #(R.filter fun a => w a ∈ U) = ∑ t ∈ U, g (N t) := by
    intro U
    rw [← sum_card_fiberwise_eq_card_filter]
    refine sum_congr rfl fun t _ => (congrArg card ?_).trans (hPc t)
    ext a
    have := @hP t a
    simp [R] at this ⊢; grind
  have hc : #R = Q := by simpa using (hR univ).trans hr
  refine ⟨R, fun c => g (m c), by omega, by omega,
    fun c => (Nat.sub_le _ _).trans_lt (Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_pos_right hjn (hm c))),
    hs.trans hc.symm, fun U V hlt => ?_⟩
  dsimp only at hlt ⊢
  have hpart := card_union_of_disjoint (disjoint_filter_filter (p := fun a => w a ∈ U) (q := fun a => w a ∈ U)
    (disjoint_compl_right (a := R)))
  rw [← filter_union, union_compl, hR, ← hN] at hpart
  rw [hR] at hlt
  have h1 := abs_le.mp (hE U Sum.inl)
  have h2 := abs_le.mp (hE V Sum.inr)
  simp only [val, Sum.elim_inl, Sum.elim_inr] at h1 h2
  have h3 : ∑ c ∈ V, (m c - g (m c)) + ∑ c ∈ V, g (m c) = ∑ c ∈ V, m c := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun c _ => Nat.sub_add_cancel (hg _)
  have h4 : #U + #V ≤ k + 3 := add_le_add (card_le_univ U) (card_le_univ V)
  by_contra hc'
  replace hc' : #(Rᶜ.filter fun a => w a ∈ U) + 2 ≤ ∑ c ∈ V, (m c - g (m c)) + B := by
    simp only [k] at hB; omega
  zify at hpart h3 hlt hc' hQB
  push_cast at h1 h2
  rw [hpart] at h1
  rw [← h3] at h2
  have p : (0:ℤ) ≤ q*Q := by positivity
  linarith [h1.1, h2.2, mul_le_mul_of_nonneg_left hc' p,
    mul_nonneg (mul_nonneg (Int.natCast_nonneg q) (sub_nonneg.2 (Int.add_one_le_of_lt hlt)))
      (show (0:ℤ) ≤ n - Q by omega),
    mul_nonneg (show (0:ℤ) ≤ q-1-#U-#V by omega) (Int.natCast_nonneg n)]
