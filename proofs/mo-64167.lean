import OMAStatements.S_mo_64167
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_mo_64167 Finset
namespace Coaches
variable {n m : ℕ}

lemma congrWinner {c : Seats} {a b : Bids} {l : List Coach}
    (h : ∀ i ∈ l, a i = b i) : winner c a l = winner c b l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [winner,h i (by simp),ih (fun j hj => h j (by simp [hj]))]

lemma stable (c : Seats) (u : Win → Coach → ℝ) (l : List Coach) (hl : l.Nodup)
    (i : Coach) (b : Bool) :
    u (winner c (Function.update (offer c u l) i b) l) i ≤
      u (winner c (offer c u l) l) i := by
  induction l with
  | nil => exact le_rfl
  | cons j l ih =>
    obtain ⟨hn,hd⟩ := List.nodup_cons.mp hl
    let a := offer c u l
    let ok := 0 < c j ∧ u (winner c a l) j ≤ u (some j) j
    let A := offer c u (j :: l)
    have hj : A j = decide ok := Function.update_self _ _ _
    have ht : ∀ x ∈ l, A x = a x := by
      intro x hx
      have h : x ≠ j := fun e => hn (e ▸ hx)
      exact Function.update_of_ne h _ _
    have he : winner c A l = winner c a l := congrWinner ht
    change u (winner c (Function.update A i b) (j :: l)) i ≤ u (winner c A (j :: l)) i
    simp only [winner,hj,he]
    by_cases e : i = j
    · subst i
      have ht' : winner c (Function.update A j b) l = winner c a l := by
        apply congrWinner
        intro x hx
        have h : x ≠ j := fun e => hn (e ▸ hx)
        rw [Function.update_of_ne h,ht x hx]
      by_cases h : ok
      · have hc : 0 < c j := h.1
        cases b <;> simp [ht',h,hc,h.2]
      by_cases h' : 0 < c j
      · have hle : u (some j) j ≤ u (winner c a l) j :=
          le_of_not_ge (fun k => h ⟨h',k⟩)
        cases b <;> simp [ht',h,h',hle]
      simp [h',ht']
    have ht' : winner c (Function.update A i b) l =
        winner c (Function.update a i b) l := by
      apply congrWinner
      intro x hx
      by_cases h : x = i
      · simp [h]
      rw [Function.update_of_ne h,Function.update_of_ne h,ht x hx]
    rw [Function.update_of_ne (Ne.symm e),hj,ht']
    split
    · exact le_rfl
    exact ih hd

variable (G : Show n m) (i : Coach) (B : Rivals n m)

lemma stageMono (t : ℕ) (c : Seats) (s : Fin n) (b : Bool)
    {V W : Fin m → Win → ℝ} (h : ∀ r w, V r w ≤ W r w) :
    stage G i B t c s b V ≤ stage G i B t c s b W := by
  apply sum_le_sum
  intro r _
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (h _ _)) (G.pos _ _ _ _)

lemma verify (P : Plan n) (V : Values n)
    (zero : ∀ c s, V 0 c s = G.terminal c s i)
    (eqn : ∀ t c s, score G i B t c s (V t) (P t c s) = V (t+1) c s)
    (ub : ∀ t c s b, score G i B t c s (V t) b ≤ V (t+1) c s) :
    optimal G i B P := by
  constructor
  · intro t c s h
    unfold follow
    split <;> simp
  have hv : ∀ T c s h, play G i B (follow P) T c s h = V T c s := by
    intro T
    induction T with
    | zero => intro c s h; exact (zero c s).symm
    | succ t ih =>
      intro c s h
      rw [play]
      simp only [ih]
      have he := eqn t c s
      unfold score at he
      cases hx : P t c s <;> rw [hx] at he <;> simpa [follow,hx] using he
  intro d hd T c s h
  rw [hv]
  induction T generalizing c s h with
  | zero => exact (zero c s).symm.le
  | succ t ih =>
    have hx (b : Bool) :
        stage G i B t c s b (fun r w =>
          play G i B d t (afterWin c w) (G.next t c s r w) ((c,s,r,b,w)::h)) ≤
          V (t+1) c s :=
      le_trans (stageMono G i B t c s b (W := fun r w =>
        V t (afterWin c w) (G.next t c s r w)) (fun _ _ => ih _ _ _)) (ub t c s b)
    rw [play]
    have hp := hd t c s h
    exact (add_le_add (mul_le_mul_of_nonneg_left (hx false) (sub_nonneg.mpr hp.2))
      (mul_le_mul_of_nonneg_left (hx true) hp.1)).trans (by apply le_of_eq; ring)


lemma reply : optimal G i B (response G i B) := by
  apply verify G i B _ (opt G i B) (fun _ _ => rfl)
  · intro t c s
    let F := score G i B t c s (opt G i B t)
    change F (decide (F false ≤ F true)) = max (F false) (F true)
    by_cases h : F false ≤ F true
    · simp [h,max_eq_right h]
    simp [h,max_eq_left (le_of_not_ge h)]
  intro t c s b
  rw [opt]
  cases b
  · exact le_max_left _ _
  exact le_max_right _ _

lemma equilibrium (L : Orders n) (hp : ∀ t c s r, G.priority t c s r = L t c s)
    (hd : ∀ t c s, (L t c s).Nodup) :
    optimal G i (profile G L) (chosen G L i) := by
  let V : Values n := fun t c s => backward G L t c s i
  have rewriteScore (t : ℕ) (c : Seats) (s : Fin n) (b : Bool) :
      score G i (profile G L) t c s (V t) b =
        let u := returns G t c s (backward G L t)
        u (winner c (Function.update (offer c u (L t c s)) i b) (L t c s)) i := by
    simp only [score,stage,profile,hp,V,returns]
  apply verify G i _ _ V (fun _ _ => rfl)
  · intro t c s
    rw [rewriteScore]
    simp only [chosen,Function.update_eq_self]
    rfl
  intro t c s b
  rw [rewriteScore]
  exact stable c (returns G t c s (backward G L t)) (L t c s) (hd t c s) i b

end Coaches

theorem OMA.solution : type_of% @OMA.S_mo_64167.main := by
  intro n m G
  exact ⟨Coaches.reply G,fun L hp hd i => Coaches.equilibrium G i L hp hd⟩

