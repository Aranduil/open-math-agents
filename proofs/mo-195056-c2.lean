import OMAStatements.S_mo_195056_c2

open OMA.S_mo_195056_c2
open scoped BigOperators

private theorem coords {a b : ℕ} (f : Fin (a+1) → Fin (b+1))
    (x : stdSimplex ℝ (Fin (a+1))) (j : Fin (b+1)) :
    (faceMap f x).val j = ∑ i, if f i = j then x.val i else 0 := by
  classical
  change FunOnFinite.linearMap ℝ ℝ f x.val j = _
  rw [FunOnFinite.linearMap_apply_apply, Finset.sum_filter]

private theorem coords_on {a b : ℕ} {f : Fin (a+1) → Fin (b+1)}
    (hf : Function.Injective f) (x : stdSimplex ℝ (Fin (a+1))) (i : Fin (a+1)) :
    (faceMap f x).val (f i) = x.val i := by
  classical
  rw [coords, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    exact if_neg (fun e => hj (hf e))
  · simp

private theorem coords_off {a b : ℕ} {f : Fin (a+1) → Fin (b+1)}
    (x : stdSimplex ℝ (Fin (a+1))) (j : Fin (b+1)) (hj : ∀ i, f i ≠ j) :
    (faceMap f x).val j = 0 := by
  rw [coords]
  simp [hj]

theorem OMA.solution : type_of% @OMA.S_mo_195056_c2.main := by
  classical
  intro X _ _ _ n α β h hzero
  have vanish : β = 0 := by
    funext σ
    let q := 1+n
    let D := ↥(stdSimplex ℝ (Fin (1+q+1)))
    let vertex : stdSimplex ℝ (Fin (q+1)) :=
      ⟨Fin.cons 1 (fun _ => 0), by
        constructor
        · intro i
          refine Fin.cases ?_ (fun j => ?_) i <;> simp
        · simp [Fin.sum_univ_succ]⟩
    obtain ⟨γ, hend, hn⟩ := h (σ vertex)
    let e : Fin (q+1+1) ≃ Fin (1+q+1) := finCongr (by omega)
    have hsum (x : D) : (∑ i, x.val (e i)) = 1 :=
      (e.sum_comp x.val).trans x.property.2
    let t (x : D) := x.val (e 0)
    have ht : Continuous t := (continuous_apply (e 0)).comp continuous_subtype_val
    have hb (x : D) : 0 ≤ t x ∧ t x ≤ 1 := by
      refine ⟨x.property.1 _, ?_⟩
      have hs := hsum x
      rw [Fin.sum_univ_succ] at hs
      have hs' : 0 ≤ ∑ i : Fin (q+1), x.val (e i.succ) :=
        Finset.sum_nonneg fun i _ => x.property.1 _
      change x.val (e 0) ≤ 1
      linarith
    let w (x : D) (i : Fin q) := x.val (e i.succ.succ)
    have hw (i : Fin q) : Continuous (fun x => w x i) :=
      (continuous_apply _).comp continuous_subtype_val
    let S (x : D) := ∑ i, w x i
    have hS : Continuous S := continuous_finset_sum Finset.univ fun i _ => hw i
    have hS₀ (x : D) : 0 ≤ S x := Finset.sum_nonneg fun i _ => x.property.1 _
    let u (x : D) := max (t x - S x) 0
    have hu : Continuous u := (ht.sub hS).max continuous_const
    let A (x : D) : stdSimplex ℝ (Fin 2) :=
      ⟨Fin.cons (u x) (fun _ => 1-u x), by
        constructor
        · intro i
          refine Fin.cases ?_ (fun j => ?_) i
          · exact le_max_right _ _
          · simp only [Fin.cons_succ, sub_nonneg]
            exact max_le (by linarith [(hb x).2, hS₀ x]) zero_le_one
        · simp [Fin.sum_univ_two]⟩
    have hA : Continuous A := by
      apply Continuous.subtype_mk
      rw [continuous_pi_iff]
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa [A] using hu
      · exact continuous_const.sub hu
    let v (x : D) (i : Fin q) := max (w x i - t x) 0
    have hv (i : Fin q) : Continuous (fun x => v x i) :=
      ((hw i).sub ht).max continuous_const
    let B (x : D) : stdSimplex ℝ (Fin (q+1)) :=
      ⟨Fin.cons (1 - ∑ i, v x i) (v x), by
        constructor
        · intro i
          refine Fin.cases ?_ (fun j => ?_) i
          · have hs := hsum x
            rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hs
            have h₀ := x.property.1 (e 0)
            have h₁ := x.property.1 (e (0 : Fin (q+1)).succ)
            simp only [Fin.cons_zero]
            have hvw : (∑ i, v x i) ≤ S x :=
              Finset.sum_le_sum fun i _ => max_le (sub_le_self _ (hb x).1) (x.property.1 _)
            dsimp [S, w] at hvw
            linarith
          · exact le_max_right _ _
        · simp [Fin.sum_univ_succ]⟩
    have hB : Continuous B := by
      apply Continuous.subtype_mk
      rw [continuous_pi_iff]
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact continuous_const.sub (continuous_finset_sum Finset.univ fun i _ => hv i)
      · simpa [B] using hv j
    have glue (x : D) (he : S x = t x) : γ (A x) = σ (B x) := by
      have hv₀ (i : Fin q) : v x i = 0 := by
        have hwi : w x i ≤ S x :=
          Finset.single_le_sum (fun j _ => x.property.1 (e j.succ.succ)) (Finset.mem_univ i)
        exact max_eq_right (sub_nonpos.mpr (he ▸ hwi))
      have hB₀ : B x = vertex := by
        apply Subtype.ext
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp [B, vertex, hv₀]
        · simp [B, vertex, hv₀]
      rw [hB₀]
      convert hend using 2
      apply Subtype.ext
      funext i
      fin_cases i <;> simp [A, u, he]
    let s : Simplex X (1+q) :=
      ⟨fun x => if S x ≤ t x then γ (A x) else σ (B x),
        (γ.continuous.comp hA).if_le (σ.continuous.comp hB) hS ht glue⟩
    have hfront : s.comp (faceMap (front 1 q)) = γ := by
      ext y
      let x := faceMap (front 1 q) y
      have ht' : t x = y.val 0 := by
        change x.val (front 1 q 0) = _
        exact coords_on (f := front 1 q)
          (fun _ _ he => Fin.ext (congrArg (fun j : Fin (1+q+1) => j.val) he)) y 0
      have hS' : S x = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        apply coords_off
        intro j hj
        have hh := congrArg Fin.val hj
        change j.val = i.val + 1 + 1 at hh
        omega
      change (if S x ≤ t x then γ (A x) else σ (B x)) = γ y
      rw [if_pos (by rw [hS']; exact (hb x).1)]
      congr 1
      apply Subtype.ext
      funext i
      have hu' : u x = y.val 0 := by simp [u, ht', hS', y.property.1]
      have hy := y.property.2
      rw [Fin.sum_univ_two] at hy
      fin_cases i
      · exact hu'
      · change 1 - u x = y.val 1
        linarith
    have hback : s.comp (faceMap (back 1 q)) = σ := by
      ext y
      let x := faceMap (back 1 q) y
      have ht' : t x = 0 := by
        apply coords_off
        intro i hi
        have hh := congrArg Fin.val hi
        change 1 + i.val = 0 at hh
        omega
      have hv' (i : Fin q) : v x i = y.val i.succ := by
        have hwi : w x i = y.val i.succ := by
          have hh : back 1 q i.succ = e i.succ.succ := Fin.ext (by change 1 + (i.val + 1) = i.val + 1 + 1; omega)
          rw [show w x i = x.val (e i.succ.succ) from rfl, ← hh]
          exact coords_on (f := back 1 q) (fun _ _ he => Fin.ext (Nat.add_left_cancel (congrArg Fin.val he))) y _
        simp [v, hwi, ht', y.property.1]
      have hBy : B x = y := by
        apply Subtype.ext
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · have hy := y.property.2
          rw [Fin.sum_univ_succ] at hy
          change 1 - (∑ j, v x j) = y.val 0
          simp only [hv']
          linarith
        · exact hv' _
      change (if S x ≤ t x then γ (A x) else σ (B x)) = σ y
      split_ifs with he
      · rw [glue x (le_antisymm he (by rw [ht']; exact hS₀ x)), hBy]
      · rw [hBy]
    have hz := congrFun hzero s
    change α (s.comp (faceMap (front 1 q))) * β (s.comp (faceMap (back 1 q))) = 0 at hz
    rw [hfront, hback] at hz
    exact (mul_eq_zero.mp hz).resolve_left hn
  refine ⟨vanish, 0, ?_⟩
  rw [vanish]
  funext s
  simp [cup]
