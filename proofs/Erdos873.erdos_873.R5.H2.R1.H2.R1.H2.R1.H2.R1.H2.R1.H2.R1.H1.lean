import OMAReductions.R_Erdos873_erdos_873_R5_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-
Erdős 873. Apache-2.0. Adapted for Lean 4.33.1 and split by proof dependencies.
Peilin Liu (with OpenAI Codex), jsp-000737-lean @ 103c3009c4563e483cc3c9ae883917f01f048851,
JSP724 and JSP737. Statement from Formal Conjectures (Copyright 2025 The Formal Conjectures Authors).
OpenAI, openai/math, lean/OAI @ 0a7d702ba75db81ba09de7600adeefcd637588c1.
Shared arithmetic and tensor library adapted from the Lean 4.33.1 port in
lefttosolve2/open-math-agents, ABC.abc.variants.quality.R3 @ cdebf15c1181655de010ca6aef6ea326b82de276
(based on openai/math @ 25d68c071b4859f800ddbe07a3d51f37830104d2).
See the repository LICENSE. Source module names are retained in comments.
-/


namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
theorem two_pow_le_ten_pow {a b : ℕ} (h : a ≤ 3 * b) : 2 ^ a ≤ 10 ^ b := by
  calc
    2 ^ a ≤ 2 ^ (3 * b) := Nat.pow_le_pow_right (by decide) h
    _ = 8 ^ b := by rw [pow_mul]; rfl
    _ ≤ 10 ^ b := Nat.pow_le_pow_left (by decide) b

end OAI.NumberTheory.Transcendence.Tensor.Diagonal

theorem OMA.solution : OMA.R_Erdos873_erdos_873_R5_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 :=
  fun {a b} h => @OAI.NumberTheory.Transcendence.Tensor.Diagonal.two_pow_le_ten_pow a b h
