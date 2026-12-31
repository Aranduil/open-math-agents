import OMAStatements.S_b2_tcs_7179
import Mathlib

-- Credit: @iKzN with OpenAI Codex
-- The marker transform specializes Tiskin's rational alignment reduction
-- to normalized mismatch weight 1/2 (arXiv:0707.3619).
-- The LCS program gets the original bits. The guards are implicit.
namespace OMA.R_b2_tcs_7179_R1

open OMA.S_b2_tcs_7179 List

def H1 : Prop :=
  let mark := fun x : List Bool => x.flatMap fun a => [none, some a]
  ∀ x y : List Bool, ∃ z : List (Option Bool),
    z <+ mark x ∧ z <+ mark y ∧
    (∀ u, u <+ mark x → u <+ mark y → u.length ≤ z.length) ∧
    z.length + ED x y = x.length + y.length

def H2 : Prop :=
  let mark := fun x : List Bool => x.flatMap fun a => [none, some a]
  ∃ (p : Program) (B : ℕ) (C ε : ℝ), 1 ≤ B ∧ 0 < ε ∧ ε ≤ 1 ∧ 0 < C ∧
    ∀ n ≥ 1, ∀ x y : List Bool, x.length = n → y.length = n →
      ∃ z : List (Option Bool), z <+ mark x ∧ z <+ mark y ∧
        (∀ u, u <+ mark x → u <+ mark y → u.length ≤ z.length) ∧
        run p (B * Nat.clog 2 (2 * n + 3)) (encode n x y)
          ⌊C * ((n : ℝ) + 1) ^ (2 - ε)⌋₊ (init (2 * n + 1)) = some z.length

-- A terminating computation stays terminated when given extra fuel.
lemma moreFuel (p : Program) (w : ℕ) (x : List ℕ) (r t t' : ℕ) (s : State)
    (ht : t ≤ t') (hr : run p w x t s = some r) : run p w x t' s = some r := by
  induction t generalizing t' s with
  | zero => simp [run] at hr
  | succ t ih =>
    cases t' with
    | zero => omega
    | succ t' =>
      rw [run] at hr ⊢
      cases h : step p w x s with
      | inl a => simpa [h] using hr
      | inr s' =>
        simp only [h] at hr
        exact ih t' s' (by omega) hr

lemma finish (q : Program) (i f w n t : ℕ) (xs : List ℕ) (s : State)
    (h₀ : q[i]? = some (.input 2 f)) (h₁ : q[i+1]? = some (.op .add 2 2 2))
    (h₂ : q[i+2]? = some (.op .sub 1 2 1)) (h₃ : q[i+3]? = none)
    (hp : s.pc = i) (hz : s.reg f = 0) (hn : 2*n < 2^w) (hr : s.reg 1 ≤ 2*n) :
    run q w (n :: xs) (t + 4) s = some (2*n - s.reg 1) := by
  have hn' : n % 2^w = n := Nat.mod_eq_of_lt (by omega)
  have hd : (n+n) % 2^w = 2*n := by rw [← two_mul, Nat.mod_eq_of_lt hn]
  have hs : (2*n + 2^w - s.reg 1) % 2^w = 2*n - s.reg 1 := by
    rw [show 2*n + 2^w - s.reg 1 = 2*n - s.reg 1 + 2^w by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  simp [run, step, hp, h₀, h₁, h₂, h₃, hz, Op.eval, hn', hd, hs, List.getD]

-- Rewrite each halt to branch to an appended epilogue using one fresh
-- initially zero register. Redirect every past-end jump to that epilogue.
lemma complement (p : Program) : ∃ q : Program,
    ∀ (w n t r : ℕ) (xs : List ℕ), 2*n < 2^w → r ≤ 2*n →
      run p w (n :: xs) t (init (2*n + 1)) = some r →
      run q w (n :: xs) (t + 4) (init (2*n + 1)) = some (2*n - r) := by
  let dst : Instr → ℕ
    | .const d _ | .op _ d _ _ | .load d _ | .input d _ => d
    | _ => 0
  let f := (p.map dst).toFinset.sup id + 1
  have fresh (i : Instr) (hi : i ∈ p) : f ≠ dst i := by
    have : dst i ≤ (p.map dst).toFinset.sup id :=
      Finset.le_sup (f := id) (List.mem_toFinset.mpr (List.mem_map_of_mem hi))
    unfold f
    omega
  let fix : Instr → Instr
    | .halt => .jumpIfZero f p.length
    | .jumpIfZero a l => .jumpIfZero a (min l p.length)
    | .jumpIfLt a b l => .jumpIfLt a b (min l p.length)
    | i => i
  let q := p.map fix ++ [.input 2 f, .op .add 2 2 2, .op .sub 1 2 1]
  refine ⟨q, ?_⟩
  intro w n t r xs hn hr
  let cap := fun s : State => { s with pc := min s.pc p.length }
  have done (s : State) (u : ℕ) (hp : s.pc = p.length) (hz : s.reg f = 0) (he : s.reg 1 = r) :
      run q w (n :: xs) (u+4) s = some (2*n - r) := by
    subst r
    apply finish q p.length f w n u xs s _ _ _ _ hp hz hn hr <;>
      unfold q <;> rw [getElem?_append_right (by simp)] <;> simp
  have sim (u : ℕ) (s : State) (hz : s.reg f = 0)
      (h : run p w (n :: xs) u s = some r) :
      run q w (n :: xs) (u + 4) (cap s) = some (2*n - r) := by
    induction u generalizing s with
    | zero => simp [run] at h
    | succ u ih =>
      rw [run] at h
      by_cases hp : s.pc < p.length
      · let i := p[s.pc]
        have hi : p[s.pc]? = some i := getElem?_eq_getElem hp
        have hq : q[s.pc]? = some (fix i) := by
          unfold q
          rw [getElem?_append_left (by simpa using hp), getElem?_map, hi]
          rfl
        have hc : cap s = s := by simp [cap, Nat.min_eq_left hp.le]
        have hpc : min (s.pc + 1) p.length = s.pc + 1 := Nat.min_eq_left hp
        have hf := fresh i (mem_of_getElem? hi)
        rw [hc, show u + 1 + 4 = u + 4 + 1 by omega, run]
        cases ei : i with
        | halt =>
          simp [step, hi, ei] at h
          simp only [step, hq, ei, fix, hz, if_true]
          exact done _ _ rfl hz h
        | jumpIfZero a l =>
          simp only [step, hi, ei] at h
          split_ifs at h <;> rename_i hh <;>
            simpa [step, hq, ei, fix, cap, hh, hpc] using ih _ (by exact hz) h
        | jumpIfLt a b l =>
          simp only [step, hi, ei] at h
          split_ifs at h <;> rename_i hh <;>
            simpa [step, hq, ei, fix, cap, hh, hpc] using ih _ (by exact hz) h
        | store a b =>
          simp only [step, hi, ei] at h
          simpa [step, hq, ei, fix, cap, hpc] using ih _ (by exact hz) h
        | _ =>
          simp only [step, hi, ei] at h
          simp only [ei, dst] at hf
          simpa [step, hq, ei, fix, cap, hpc] using
            ih _ (by simp [hz, hf]) h
      · have ho : p[s.pc]? = none := getElem?_eq_none (by omega)
        simp [step, ho] at h
        exact done _ _ (by simp [cap, Nat.min_eq_right (by omega : p.length ≤ s.pc)]) hz h
  intro h
  have hf : f ≠ 0 := by simp [f]
  simpa [cap, init] using sim t (init (2*n+1)) (by simp [init, hf]) h

lemma budget (C ε : ℝ) (n : ℕ) (hc : 0 < C) (he : ε ≤ 1) :
    ⌊C * ((n : ℝ) + 1) ^ (2 - ε)⌋₊ + 4 ≤ ⌊(C + 4) * ((n : ℝ) + 1) ^ (2 - ε)⌋₊ := by
  have hx : 1 ≤ ((n : ℝ) + 1) ^ (2 - ε) :=
    Real.one_le_rpow (by simp) (by linarith)
  apply Nat.le_floor
  push_cast
  linarith only [hx, Nat.floor_le
    (by positivity : 0 ≤ C * ((n : ℝ) + 1) ^ (2 - ε))]

lemma fits (n B : ℕ) (hb : 1 ≤ B) :
    2*n < 2 ^ (B * Nat.clog 2 (2*n+3)) := by
  exact lt_of_lt_of_le (by omega : 2*n < 2*n+3) ((Nat.le_pow_clog (by decide : 1 < 2)
    (2*n+3)).trans (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left _ hb)))

theorem main : H1 → H2 → type_of% @OMA.S_b2_tcs_7179.main := by
  rintro score ⟨p, B, C, ε, hb, he, he', hc, hp⟩
  obtain ⟨q, hq⟩ := complement p
  refine ⟨q, B, C + 4, ε, hb, he, he', by positivity, ?_⟩
  intro n hn x y hx hy
  obtain ⟨z, zx, zy, hz, hr⟩ := hp n hn x y hx hy
  obtain ⟨u, ux, uy, hu, hs⟩ := score x y
  have eq := Nat.le_antisymm (hz u ux uy) (hu z zx zy)
  have heq : z.length + ED x y = 2*n := by omega
  have h := hq _ n _ z.length _ (fits n B hb) (by omega) hr
  rw [show 2*n - z.length = ED x y by omega] at h
  exact moreFuel _ _ _ _ _ _ _ (budget C ε n hc he') h

end OMA.R_b2_tcs_7179_R1
