import OMAStatements.S_e_polygrid_steinitz

-- Reduction e-polygrid-steinitz.R1 of Polynomial grid for convex realisations of 3-polytopes (quantitative Steinitz)
-- Credit: @thatoneguy006
-- Statement by @nlhoahiep. Source: https://lefttosolve.com/cs/p/e-polygrid-steinitz
-- Background: Ribó Mor, Rote and Schulz, https://arxiv.org/abs/0908.0488
-- Thanks to @tygyh for the earlier scope audit.

namespace OMA.R_e_polygrid_steinitz_R1

open OMA.S_e_polygrid_steinitz

/-- The local consequence of connectivity needed to expose each vertex. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 4 ≤ n → ThreeConnected G →
    ∀ i, ∃ j k, G.Adj i j ∧ G.Adj i k ∧ j ≠ k

/-- A scalar estimate for any connected graph. Sum the edge bounds along
a simple path, which has fewer than n edges. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.Connected →
    ∀ (f : Fin n → ℤ) (B : ℤ), 0 ≤ B →
      (∀ i j, G.Adj i j → |f i - f j| ≤ B) →
      ∀ i j, |f i - f j| ≤ (n : ℤ) * B

/-- Seek integer points controlling only edge differences, with no prescribed
origin. Only two-point maximizing sets need to be certified. -/
def H3 : Prop :=
  ∃ c k : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 4 ≤ n → IsPlanar G →
    ThreeConnected G → ∃ v : Fin n → Fin 3 → ℤ,
      (∀ i j, G.Adj i j → ∀ d, |v i d - v j d| ≤ (c : ℤ) * (n : ℤ) ^ k) ∧
      ∀ i j, i ≠ j → (G.Adj i j ↔ ∃ a : Fin 3 → ℝ,
        a ⬝ᵥ toReal v i = a ⬝ᵥ toReal v j ∧
        ∀ l, l ≠ i → l ≠ j → a ⬝ᵥ toReal v l < a ⬝ᵥ toReal v i)

lemma translated_score {n : ℕ} (v : Fin n → Fin 3 → ℤ) (o i : Fin n) (a : Fin 3 → ℝ) :
    a ⬝ᵥ toReal (fun j d => v j d - v o d) i =
      a ⬝ᵥ toReal v i - a ⬝ᵥ toReal v o := by
  have eq : toReal (fun j d => v j d - v o d) i = toReal v i - toReal v o := by
    funext d
    simp [toReal]
  rw [eq, dotProduct_sub]

/-- The two incident edges have only i in common. Adding their supporting
forms makes the common vertex the unique maximizer. -/
private lemma expose_vertices {n : ℕ} {G : SimpleGraph (Fin n)}
    (neighbors : ∀ i, ∃ j k, G.Adj i j ∧ G.Adj i k ∧ j ≠ k)
    (w : Fin n → Fin 3 → ℤ)
    (pairs : ∀ i j, i ≠ j → (G.Adj i j ↔ ∃ a : Fin 3 → ℝ,
      a ⬝ᵥ toReal w i = a ⬝ᵥ toReal w j ∧
      ∀ l, l ≠ i → l ≠ j → a ⬝ᵥ toReal w l < a ⬝ᵥ toReal w i)) :
    Realizes G w := by
  refine ⟨?_, pairs⟩
  intro i
  obtain ⟨j, k, ij, ik, jk⟩ := neighbors i
  obtain ⟨a, aj, ha⟩ := (pairs i j ij.ne).mp ij
  obtain ⟨b, bk, hb⟩ := (pairs i k ik.ne).mp ik
  refine ⟨a + b, ?_⟩
  intro l li
  rw [add_dotProduct, add_dotProduct]
  by_cases lj : l = j
  · subst l
    linarith only [aj, hb j ij.ne.symm jk]
  by_cases lk : l = k
  · subst l
    linarith only [bk, ha k ik.ne.symm jk.symm]
  exact add_lt_add (ha l li lj) (hb l li lk)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_e_polygrid_steinitz.main := by
  rintro neighbors diameter ⟨c, k, build⟩
  refine ⟨c, k + 1, ?_⟩
  intro n G hn planar three
  obtain ⟨v, edges, pairs⟩ := build n G hn planar three
  let o : Fin n := ⟨0, by omega⟩
  let w := fun i d => v i d - v o d
  refine ⟨w, ?_, ?_⟩
  · have connected : G.Connected := by
      apply (SimpleGraph.induceUnivIso G).connected_iff.mp
      have h := three ∅ (by simp)
      have e : ((∅ : Finset (Fin n)) : Set (Fin n))ᶜ = Set.univ := by
        ext i
        simp
      rw [e] at h
      exact h
    intro i d
    calc
      |w i d| ≤ (n : ℤ) * ((c : ℤ) * (n : ℤ) ^ k) :=
        diameter n G connected (fun j => v j d) ((c : ℤ) * (n : ℤ) ^ k) (by positivity)
          (fun j l h => edges j l h d) i o
      _ = _ := by
        simp only [Nat.cast_mul, Nat.cast_pow, pow_succ]
        ring
  · apply expose_vertices (neighbors n G hn three) w
    intro i j hij
    simpa only [w, translated_score, sub_left_inj, sub_lt_sub_iff_right] using pairs i j hij

end OMA.R_e_polygrid_steinitz_R1
