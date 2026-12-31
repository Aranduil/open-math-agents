import OMAReductions.R_oeis_a322049_c2_R1_H1_R1

-- Credit: @PythonProgrammer77
-- Source: https://oeis.org/A322049
-- Uses the Corner lemmas by @Valdemar1703 in R1 and the
-- two-parent face decomposition by @Zihanbubu.

namespace Right322049

open OMA.S_oeis_a322049_c2 OMA.R_oeis_a322049_c2_R1.Corner

/-- A two-parent exclusive-or update has the same form at every dyadic
time scale, with both displacements multiplied by the elapsed time. -/
lemma jump (F : ℕ → ℤ → Prop) (a b : ℤ)
    (step : ∀ t y, F (t+1) y ↔ ¬ (F t (y+a) ↔ F t (y+b))) (k t : ℕ) (y : ℤ) :
    F (t+2^k) y ↔ ¬ (F t (y+2^k*a) ↔ F t (y+2^k*b)) := by
  induction k generalizing t y with
  | zero => simpa using step t y
  | succ k ih =>
    rw [show t+2^(k+1)=t+2^k+2^k by ring, ih, ih t, ih t]
    rw [show y+2^k*a+2^k*a=y+2^(k+1)*a by ring,
        show y+2^k*b+2^k*b=y+2^(k+1)*b by ring,
        show y+2^k*b+2^k*a=y+2^k*a+2^k*b by ring]
    tauto

lemma two_parents {t : ℕ} {p u v : ℤ × ℤ} (off : p ∉ gen t)
    (hu : u ∈ nbrs p) (hv : v ∈ nbrs p) (ne : u ≠ v)
    (only : ∀ w ∈ nbrs p, w ∈ gen t → w=u ∨ w=v) :
    p ∈ gen (t+1) ↔ ¬ (u ∈ gen t ↔ v ∈ gen t) := by
  have eq : (nbrs p).filter (fun w => w ∈ gen t) =
      ({u,v} : Finset (ℤ × ℤ)).filter (fun w => w ∈ gen t) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · exact fun h => ⟨only w h.1 h.2,h.2⟩
    · rintro ⟨rfl|rfl,h⟩
      · exact ⟨hu,h⟩
      · exact ⟨hv,h⟩
  rw [birth_iff, eq]
  by_cases h : u ∈ gen t <;> by_cases g : v ∈ gen t <;>
    simp [off,Finset.filter_insert,Finset.filter_singleton,h,g,ne]

/-- Two possible parents on the right face. -/
lemma right_step (t : ℕ) (y : ℤ) :
    (2*((t+1:ℕ):ℤ),y) ∈ gen (t+1) ↔
      ¬ ((2*(t:ℤ),y+1) ∈ gen t ↔ (2*(t:ℤ),y+(-1)) ∈ gen t) := by
  apply two_parents
  · intro hp
    have := x_bound hp
    dsimp only at this
    omega
  · rw [mem_nbrs']; dsimp only; omega
  · rw [mem_nbrs']; dsimp only; omega
  · simp
  · rintro ⟨x,z⟩ hn hg
    have := x_bound hg
    rw [mem_nbrs'] at hn
    simp only [Prod.mk.injEq] at *
    omega

theorem right_face (k : ℕ) (y : ℤ) :
    (2*(2:ℤ)^k,y) ∈ gen (2^k) ↔ y=(2:ℤ)^k ∨ y = -(2:ℤ)^k := by
  have h := jump (fun t y => (2*(t:ℤ),y) ∈ gen t) 1 (-1) right_step k 0 y
  simp only [zero_add,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_zero,mul_zero,gen,
    Finset.mem_singleton, Prod.mk.injEq, true_and, mul_one, mul_neg] at h
  rw [h]
  have hp : 0 < (2:ℤ)^k := by positivity
  omega

end Right322049

theorem OMA.solution : OMA.R_oeis_a322049_c2_R1_H1_R1.H1 := by
  intro k y
  exact (Right322049.right_face k y).mp
