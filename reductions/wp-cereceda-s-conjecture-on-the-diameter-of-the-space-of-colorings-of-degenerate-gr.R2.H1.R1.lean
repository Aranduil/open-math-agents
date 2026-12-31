import OMAReductions.R_wp_cereceda_s_conjecture_on_the_diameter_of_the_space_of_colorings_of_degenerate_gr_R2

-- Credit: @qixingyiguan
namespace OMA.R_wp_cereceda_s_conjecture_on_the_diameter_of_the_space_of_colorings_of_degenerate_gr_R2_H1_R1

open OMA.S_wp_cereceda_s_conjecture_on_the_diameter_of_the_space_of_colorings_of_degenerate_gr
open SimpleGraph

private def agrees {n m : ℕ} {G : SimpleGraph (Fin n)}
    (e : Equiv.Perm (Fin n)) (a c : G.Coloring (Fin m)) (k : ℕ) : Prop :=
  ∀ j : Fin n, j.val < k → a (e j) = c (e j)

/-- Only clear a blocked color from a single neighborhood. Earlier vertices
need to be restored at the endpoint, but can move during the walk. -/
def H1 : Prop :=
  ∀ d : ℕ, ∃ C : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)), IsDegenerate G d →
    ∃ (c : G.Coloring (Fin (d+2))) (e : Equiv.Perm (Fin n)),
      ∀ (i : Fin n) (a : G.Coloring (Fin (d+2))),
        (recoloringGraph G (d+2)).edist a c ≠ ⊤ → agrees e a c i.val →
        (∃ w, G.Adj (e i) w ∧ a w = c (e i)) →
        ∃ b : G.Coloring (Fin (d+2)), agrees e b c i.val ∧
          (∀ w, G.Adj (e i) w → b w ≠ c (e i)) ∧
          (recoloringGraph G (d+2)).edist a b ≤ (C*n : ℕ)

/-- Install an available color, without disturbing any other vertex. -/
def H2 : Prop :=
  ∀ (n m : ℕ) (G : SimpleGraph (Fin n)) (v : Fin n) (a : G.Coloring (Fin m))
    (t : Fin m), (∀ w, G.Adj v w → a w ≠ t) →
      ∃ b : G.Coloring (Fin m), b v = t ∧ (∀ w, w ≠ v → b w = a w) ∧
        (recoloringGraph G m).edist a b ≤ 1

theorem install : H2 := by
  intro n m G v a t free
  by_cases eq : a v = t
  · exact ⟨a, eq, fun _ _ => rfl, by simp⟩
  let f (w : Fin n) := if w = v then t else a w
  have valid : ∀ {x y}, G.Adj x y → f x ≠ f y := by
    intro x y h
    by_cases hx : x = v
    · subst x
      simpa [f, h.ne.symm] using (free y h).symm
    by_cases hy : y = v
    · subst y
      simpa [f, hx] using free x h.symm
    simpa [f, hx, hy] using a.valid h
  let b := Coloring.mk f valid
  have bv : b v = t := if_pos rfl
  have bw (w) (hw : w ≠ v) : b w = a w := if_neg hw
  refine ⟨b, bv, bw, edist_le_one_iff_adj_or_eq.mpr (Or.inl ?_)⟩
  have ne : a v ≠ b v := bv.symm ▸ eq
  exact ⟨fun h => ne (congrArg (fun z : G.Coloring (Fin m) => z v) h),
    Or.inl ⟨v, ne, fun w hw => (bw w hw).symm⟩⟩

theorem main : H1 → H2 → OMA.R_wp_cereceda_s_conjecture_on_the_diameter_of_the_space_of_colorings_of_degenerate_gr_R2.H1 := by
  intro clear put d
  obtain ⟨C, hC⟩ := clear d
  refine ⟨C+1, Nat.succ_pos _, ?_⟩
  intro n G hd
  obtain ⟨c, e, step⟩ := hC n G hd
  refine ⟨c, ?_⟩
  intro a ha
  let R := recoloringGraph G (d+2)
  have sweep : ∀ k : ℕ, k ≤ n → ∃ b, agrees e b c k ∧
      R.edist a b ≤ (k * (C*n+1) : ℕ) := by
    intro k hk
    induction k with
    | zero => exact ⟨a, fun _ h => by omega, by simp⟩
    | succ k ih =>
      obtain ⟨b, hb, db⟩ := ih (by omega)
      let i : Fin n := ⟨k, hk⟩
      have conn : R.edist b c ≠ ⊤ := by
        have ab : R.edist a b ≠ ⊤ := ne_of_lt (lt_of_le_of_lt db (ENat.natCast_lt_top _))
        exact edist_ne_top_iff_reachable.mpr
          ((reachable_of_edist_ne_top ab).symm.trans (reachable_of_edist_ne_top ha))
      have aux : ∃ u, agrees e u c k ∧ (∀ w, G.Adj (e i) w → u w ≠ c (e i)) ∧
          R.edist b u ≤ (C*n : ℕ) := by
        by_cases block : ∃ w, G.Adj (e i) w ∧ b w = c (e i)
        · exact step i b conn hb block
        · exact ⟨b, hb, fun w h eq => block ⟨w, h, eq⟩, by simp⟩
      obtain ⟨u, hu, free, du⟩ := aux
      obtain ⟨v, hv, same, dv⟩ := put n _ G (e i) u (c (e i)) free
      refine ⟨v, ?_, ?_⟩
      · intro j hj
        by_cases hji : j = i
        · subst j
          exact hv
        have ne : j.val ≠ k := fun h => hji (Fin.ext h)
        exact (same _ (e.injective.ne hji)).trans (hu j (by omega))
      · calc
          R.edist a v ≤ R.edist a b + R.edist b v := SimpleGraph.edist_triangle
          _ ≤ R.edist a b + (R.edist b u + R.edist u v) :=
            add_le_add_right SimpleGraph.edist_triangle _
          _ ≤ ↑(k * (C*n+1)) + (↑(C*n) + (1 : ℕ∞)) :=
            add_le_add db (add_le_add du dv)
          _ = ↑((k+1) * (C*n+1)) := by push_cast; ring
  obtain ⟨b, hb, db⟩ := sweep n le_rfl
  have bc : b = c := by
    apply RelHom.ext
    intro x
    obtain ⟨j, rfl⟩ := e.surjective x
    exact hb j j.isLt
  subst b
  apply db.trans
  have h : n * (C*n+1) ≤ (C+1)*n^2 := by
    nlinarith [Nat.le_mul_self n]
  exact_mod_cast h

end OMA.R_wp_cereceda_s_conjecture_on_the_diameter_of_the_space_of_colorings_of_degenerate_gr_R2_H1_R1
