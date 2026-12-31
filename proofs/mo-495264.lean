import OMAStatements.S_mo_495264
import Mathlib

open OMA.S_mo_495264 in
lemma cy {A : Type} {m : A → A → Prop} {a : A} {p : ℕ} (h : Cyc m a p) (k : ℕ) :
    Cyc m a (p * k) := by
  obtain ⟨x, h0, hp, h⟩ := h
  refine ⟨fun i => x (i % p), by simp [h0], by simp [h0], fun i hi => ?_⟩
  have hp0 : p ≠ 0 := by rintro rfl; simp at hi
  have := Nat.mod_lt i (Nat.pos_of_ne_zero hp0)
  show m (x (i % p)) (x ((i + 1) % p))
  rcases Nat.lt_or_ge (i % p + 1) p with h1 | h1
  · rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt h1]
    exact h _ (by omega)
  · obtain hh : i % p + 1 = p := by omega
    have := h (i % p) (by omega)
    rw [← Nat.mod_add_mod, hh, Nat.mod_self, h0]
    rwa [hh, hp] at this

theorem OMA.solution : type_of% @OMA.S_mo_495264.main := by
  intro A m
  refine ⟨fun h a b => h m (fun c _ => ⟨fun _ => c, rfl, rfl, by simp⟩) a b (fun _ => Iff.rfl)
    fun _ => Iff.rfl,
    fun _ h a b ⟨p, hp, ha⟩ ⟨q, hq, hb⟩ => h (p * q) (Nat.mul_pos hp hq)
      (fun y z => ((z = a ∨ z = b) ∧ m y z) ∨ ((z ≠ a ∧ z ≠ b) ∧ ¬ m y z)) (fun c hc => ?_) a b
      (fun y => by simp) fun y => by simp⟩
  obtain rfl | h1 := eq_or_ne c a
  · exact cy ha q
  obtain rfl | h2 := eq_or_ne c b
  · rw [Nat.mul_comm]; exact cy hb p
  have := hc a
  simp [h1, h2] at this
