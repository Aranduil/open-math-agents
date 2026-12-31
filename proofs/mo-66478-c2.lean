import OMAStatements.S_mo_66478_c2

open OMA.S_mo_66478_c2
open Function Finset

noncomputable section
open Classical

private def fixedSet {n : ℕ} (f : Fin n → Fin n) : Finset (Fin n) :=
  univ.filter fun x => f x = x

private theorem fiberExt {n : ℕ} {s t : Finset (Fin n)}
    {f : {x : Fin n // x ∉ s} → s} {g : {x : Fin n // x ∉ t} → t}
    (h : s = t) (hf : ∀ x y, x.val = y.val → (f x).val = (g y).val) : HEq f g := by
  subst t
  exact heq_of_eq (funext fun x => Subtype.ext (hf x x rfl))

private def idemEquiv (n : ℕ) :
    {f : Fin n → Fin n // f ∘ f = f} ≃
      Σ s : Finset (Fin n), ({x : Fin n // x ∉ s} → {x : Fin n // x ∈ s}) where
  toFun f := ⟨fixedSet f.1, fun x => ⟨f.1 x, by
    simpa [fixedSet] using congrFun f.2 x.1⟩⟩
  invFun p := ⟨fun x => if h : x ∈ p.1 then x else p.2 ⟨x, h⟩, by
    funext x
    change (if h : (if h' : x ∈ p.1 then x else (p.2 ⟨x, h'⟩).1) ∈ p.1 then
      (if h' : x ∈ p.1 then x else (p.2 ⟨x, h'⟩).1)
      else (p.2 ⟨_, h⟩).1) = _
    split_ifs with hx hy
    · rfl
    · rfl
    · exact (hy (p.2 ⟨x, hx⟩).2).elim⟩
  left_inv f := by
    apply Subtype.ext
    funext x
    change (if x ∈ fixedSet f.1 then x else f.1 x) = f.1 x
    by_cases hx : x ∈ fixedSet f.1
    · rw [if_pos hx]
      symm
      simpa [fixedSet] using hx
    · rw [if_neg hx]
  right_inv p := by
    rcases p with ⟨s, g⟩
    have hs : fixedSet (fun x => if h : x ∈ s then x else (g ⟨x, h⟩).1) = s := by
      ext x
      by_cases hx : x ∈ s
      · simp [fixedSet, hx]
      · have hn : (g ⟨x, hx⟩).1 ≠ x := fun e => hx (e ▸ (g ⟨x, hx⟩).2)
        simp [fixedSet, hx, hn]
    apply Sigma.ext hs
    apply fiberExt hs
    rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
    change x = y at hxy
    subst y
    change (if h : x ∈ s then x else (g ⟨x, h⟩).1) = _
    rw [dif_neg hy]

private theorem countIdem (n : ℕ) :
    (univ.filter (fun f : Fin n → Fin n => f ∘ f = f)).card = idemCount n := by
  rw [← Fintype.card_subtype]
  rw [Fintype.card_congr (idemEquiv n), Fintype.card_sigma]
  simp only [Fintype.card_fun, Fintype.card_coe, Fintype.card_subtype_compl, Fintype.card_fin]
  unfold idemCount
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (s := univ)]
  · apply sum_congr rfl
    intro k hk
    have he : (univ.filter fun s : Finset (Fin n) => s.card = k) =
        (univ : Finset (Fin n)).powersetCard k := by
      ext s
      simp
    rw [he]
    calc
      ∑ s ∈ (univ : Finset (Fin n)).powersetCard k, s.card ^ (n - s.card) =
          ∑ _s ∈ (univ : Finset (Fin n)).powersetCard k, k ^ (n - k) := by
            apply sum_congr rfl
            intro s hs
            rw [(mem_powersetCard.mp hs).2]
      _ = _ := by rw [Finset.sum_const, Nat.nsmul_eq_mul, card_powersetCard, card_univ, Fintype.card_fin]
  · intro s hs
    simpa using Nat.lt_succ_of_le (Finset.card_le_univ s)

private theorem idemIter {α : Type*} {f : α → α} (hf : f ∘ f = f) (k : ℕ) :
    f^[k + 1] = f := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ, ih, hf]

private theorem period (n m : ℕ) (hm : n ≤ m) (f : Fin n → Fin n) :
    f^[m + periodLcm n] = f^[m] := by
  funext x
  let a : Fin (n + 1) → Fin n := fun i => f^[i.val] x
  have hn : ¬ Injective a := by
    intro h
    have hc := Fintype.card_le_of_injective a h
    simp at hc
  obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp hn
  have hrep : ∃ i j : Fin (n + 1), i < j ∧ a i = a j := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨i, j, h, hij⟩
    · exact ⟨j, i, h, hij.symm⟩
  obtain ⟨i, j, hlt, heq⟩ := hrep
  let d := j.val - i.val
  have hd : d ∣ periodLcm n := by
    apply Finset.dvd_lcm (f := id)
    simp only [Finset.mem_Icc]
    have hi := i.isLt
    have hj := j.isLt
    change i.val < j.val at hlt
    omega
  have hdi : f^[d] (f^[i.val] x) = f^[i.val] x := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel (Nat.le_of_lt hlt)]
    exact heq.symm
  obtain ⟨q, hq⟩ := hd
  have hfix : f^[d * q] (f^[i.val] x) = f^[i.val] x := by
    clear hq
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, Function.iterate_add_apply, hdi, ih]
  have hi : i.val ≤ m := le_trans (Nat.le_of_lt_succ i.isLt) hm
  rw [hq, ← Nat.sub_add_cancel hi, Nat.add_assoc, Nat.add_comm i.val,
    Function.iterate_add_apply, Function.iterate_add_apply, hfix,
    Function.iterate_add_apply]

private theorem allPerm (n m : ℕ) (hc : Nat.Coprime m (periodLcm n))
    (p : Equiv.Perm (Fin n)) : (p : Fin n → Fin n) ∈ powerImage n m := by
  have hp : p ^ periodLcm n = 1 := by
    apply Equiv.ext
    intro x
    have hh : p ^ (n + periodLcm n) = p ^ n := Equiv.ext fun y => by
      simpa only [← Equiv.Perm.coe_pow] using congrFun (period n n le_rfl (p : Fin n → Fin n)) y
    rw [pow_add, ← mul_one (p ^ n)] at hh
    exact congrArg (fun q : Equiv.Perm (Fin n) => q x) (mul_left_cancel hh)
  have hd := orderOf_dvd_of_pow_eq_one hp
  have hcop := hc.coprime_dvd_right hd
  obtain ⟨q, hq⟩ := exists_pow_eq_self_of_coprime hcop
  have he : (p ^ q) ^ m = p := by
    rwa [← pow_mul, Nat.mul_comm, pow_mul]
  exact mem_image.mpr ⟨((p ^ q : Equiv.Perm (Fin n)) : Fin n → Fin n), mem_univ _, by
    rw [← Equiv.Perm.coe_pow, he]⟩

theorem OMA.solution : type_of% @OMA.S_mo_66478_c2.main := by
  have sub (n m : ℕ) (hm : 1 ≤ m) :
      univ.filter (fun f : Fin n → Fin n => f ∘ f = f) ⊆ powerImage n m := by
    intro f hf
    exact mem_image.mpr ⟨f, mem_univ _, by
      rw [← Nat.sub_add_cancel hm]
      exact idemIter (mem_filter.mp hf).2 _⟩
  refine ⟨countIdem, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n m hm
    exact ⟨countIdem n ▸ card_le_card (sub n m hm), by
      simpa using card_le_univ (powerImage n m)⟩
  · intro n
    simp [powerImage]
  · rintro n m₁ m₂ ⟨k, rfl⟩ f hf
    obtain ⟨g, -, rfl⟩ := mem_image.mp hf
    exact mem_image.mpr ⟨g^[k], mem_univ _, by rw [← Function.iterate_mul, Nat.mul_comm]⟩
  · intro n m hm _
    refine ⟨period n m hm, congrArg Finset.card ?_⟩
    unfold powerImage
    congr 1
    funext f
    exact period n m hm f
  · rintro n m hm hpos ⟨k, hk⟩
    rw [← countIdem]
    apply le_antisymm _ (card_le_card (sub n m hpos))
    apply card_le_card
    intro f hf
    obtain ⟨g, -, rfl⟩ := mem_image.mp hf
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [← Function.iterate_add]
    nth_rw 2 [hk]
    clear hk
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ, ← Nat.add_assoc, period n _ (by omega), ih]
  · intro n m _ hc
    have h := card_le_card (show univ.image (fun p : Equiv.Perm (Fin n) => (p : Fin n → Fin n)) ⊆
        powerImage n m from fun f hf => by
      obtain ⟨p, -, rfl⟩ := mem_image.mp hf
      exact allPerm n m hc p)
    rwa [card_image_of_injective _ (fun p q h => Equiv.ext (congrFun h)), card_univ,
      Fintype.card_perm, Fintype.card_fin] at h

end
