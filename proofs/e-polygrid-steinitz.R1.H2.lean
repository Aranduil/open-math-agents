import OMAReductions.R_e_polygrid_steinitz_R1

private lemma walk_bound {n : ℕ} {G : SimpleGraph (Fin n)} {f : Fin n → ℤ} {B : ℤ}
    (hadj : ∀ i j, G.Adj i j → |f i - f j| ≤ B)
    {u v : Fin n} (w : G.Walk u v) : |f u - f v| ≤ (w.length : ℤ) * B := by
  induction w with
  | nil =>
    simp
  | @cons a b c hab w ih =>
    have h1 : |f a - f b| ≤ B := hadj a b hab
    have htri : |f a - f c| ≤ |f a - f b| + |f b - f c| := by
      simpa [sub_add_sub_cancel] using abs_add_le (f a - f b) (f b - f c)
    simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

theorem OMA.solution : OMA.R_e_polygrid_steinitz_R1.H2 := by
  intro n G hconn f B hB hadj i j
  obtain ⟨p⟩ := hconn i j
  let q := p.toPath
  have hnodup : q.1.support.Nodup := q.2.support_nodup
  have hcard : q.1.support.length ≤ Fintype.card (Fin n) := hnodup.length_le_card
  have hsupp : q.1.support.length = q.1.length + 1 := q.1.length_support
  have hfin : Fintype.card (Fin n) = n := Fintype.card_fin n
  have hlen : q.1.length ≤ n := by omega
  have h1 : |f i - f j| ≤ (q.1.length : ℤ) * B := walk_bound hadj q.1
  have h2 : (q.1.length : ℤ) * B ≤ (n : ℤ) * B :=
    mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hlen) hB
  exact le_trans h1 h2
