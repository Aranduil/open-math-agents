import OMAReductions.R_oeis_a177356_R1_H1_R3_H2_R1_H2_R1_H2_R1

-- First even layer with a common nonzero value and admissible surviving seeds.
-- Parent: https://github.com/lefttosolve2/open-math-agents/pull/407993
namespace OMA.R_oeis_a177356_R1_H1_R3_H2_R1_H2_R1_H2_R1_H1_R1
open OMA.S_oeis_a177356 (rumorSeq)
open OMA.R_oeis_a177356_R1_H1_R3_H2_R1_H2_R1 (keep_zero coincide advance)

private theorem code (n w k : Nat) (_hn : 40 ≤ n) (en : n%2 = 0)
    (hw : w < n) (ew : w%2 = 0) :
    let N := n+2*k+2
    let x := rumorSeq 2 n w (2*k)
    let y := rumorSeq 2 n w (2*(k+1))
    x%2 = 0 ∧ (4*x = y ∨ 4*x = y+N ∨
      4*x + 2 = y+2*N ∨ 4*x + 2 = y+3*N) := by
  have state : rumorSeq 2 n w (2*k) < n+2*k ∧ rumorSeq 2 n w (2*k)%2 = 0 := by
    generalize he : 2*k = t
    cases t with
    | zero => exact ⟨by simpa [rumorSeq] using hw, ew⟩
    | succ i =>
      constructor
      · rw [Nat.add_comm n (i+1)]; exact Nat.mod_lt _ (by omega)
      · have d : 2 ∣ i+1+n := by omega
        let q := 2 * rumorSeq 2 n w i / (i+1+n)
        have s : rumorSeq 2 n w (i+1) + q*(i+1+n) = 2*rumorSeq 2 n w i := by
          rw [Nat.mul_comm q]; exact Nat.mod_add_div _ _
        obtain ⟨z,hz⟩ := Nat.dvd_mul_left_of_dvd d q
        omega
  dsimp only
  rw [show 2*(k+1) = 2*k+1+1 by omega]
  refine ⟨state.2, ?_⟩
  let x := rumorSeq 2 n w (2*k)
  let m := 2*k+1+n
  have bounds : x < n+2*k := state.1
  have out : rumorSeq 2 n w (2*k+1+1) = 2*(2*x%m)%(2*k+1+1+n) := rfl
  rw [out]
  have step : 2*x = 2*x%m ∨ 2*x = 2*x%m + m := by
    by_cases h : 2*x < m
    · left; rw [Nat.mod_eq_of_lt h]
    right
    rw [Nat.mod_eq_sub_mod (by omega : m ≤ 2*x), Nat.mod_eq_of_lt (by omega)]
    omega
  have b := Nat.mod_lt (2*x) (show 0 < m by omega)
  by_cases l : 2*(2*x%m) < 2*k+1+1+n
  · rw [Nat.mod_eq_of_lt l]
    omega
  rw [Nat.mod_eq_sub_mod (Nat.le_of_not_gt l), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem collision (N x b y : Nat) (e : N%2 = 0)
    (ex : x%2 = 0) (eb : b%2 = 0) (ne : x ≠ b)
    (p : 4*x = y ∨ 4*x = y+N ∨ 4*x+2 = y+2*N ∨ 4*x+2 = y+3*N)
    (q : 4*b = y ∨ 4*b = y+N ∨ 4*b+2 = y+2*N ∨ 4*b+2 = y+3*N) :
    N%8 = 0 ∨ (N%8 = 2 ∧ y%8 = 6) ∨ N%8 = 6 := by
  rcases p with p|p|p|p <;> rcases q with q|q|q|q <;> omega

def H1 : Prop :=
  ∀ a v u k : Nat, 10 ≤ a → a%2 = 0 → v < 4*a → v%8 = 6 →
    (v ≤ a ∨ (a%8 = 0 ∧ v ≤ 2*a) ∨ 3*a < v) →
    4 ≤ u → u%8 = 4 →
    (∀ i ≤ u, 2 < rumorSeq 2 (4*a) v i) →
    4*rumorSeq 2 (4*a) v u = 4*a+u+4 →
    let N := 4*a+2*k+2
    let z := fun w => rumorSeq 2 (4*a) w (2*k)
    let y := rumorSeq 2 (4*a) v (2*(k+1))
    N%8 = 0 → y ≠ 0 →
    (∃ w < 4*a, w%2 = 0 ∧ z w ≠ 0 ∧ z w ≠ z v) →
    (∀ w < 4*a, w%2 = 0 →
      z w = 0 ∨ 4*z w = N ∨
      (v ≤ w ∧ w%8 = 6 ∧
        (4*z w = y ∨ 4*z w = y+N ∨
         4*z w + 2 = y+2*N ∨ 4*z w + 2 = y+3*N))) →
    ∃ t : Nat, rumorSeq 2 N y t = 0

def H2 : Prop :=
  ∀ a v u k : Nat, 10 ≤ a → a%2 = 0 → v < 4*a → v%8 = 6 →
    (v ≤ a ∨ (a%8 = 0 ∧ v ≤ 2*a) ∨ 3*a < v) →
    4 ≤ u → u%8 = 4 →
    (∀ i ≤ u, 2 < rumorSeq 2 (4*a) v i) →
    4*rumorSeq 2 (4*a) v u = 4*a+u+4 →
    let N := 4*a+2*k+2
    let z := fun w => rumorSeq 2 (4*a) w (2*k)
    let y := rumorSeq 2 (4*a) v (2*(k+1))
    N%8 = 2 → y%8 = 6 →
    (∃ w < 4*a, w%2 = 0 ∧ z w ≠ 0 ∧ z w ≠ z v) →
    (∀ w < 4*a, w%2 = 0 →
      z w = 0 ∨
      (v ≤ w ∧ w%8 = 6 ∧
        (4*z w = y+N ∨ 4*z w + 2 = y+2*N))) →
    ∃ t : Nat, rumorSeq 2 N y t = 0

def H3 : Prop :=
  ∀ a v u k : Nat, 10 ≤ a → a%2 = 0 → v < 4*a → v%8 = 6 →
    (v ≤ a ∨ (a%8 = 0 ∧ v ≤ 2*a) ∨ 3*a < v) →
    4 ≤ u → u%8 = 4 →
    (∀ i ≤ u, 2 < rumorSeq 2 (4*a) v i) →
    4*rumorSeq 2 (4*a) v u = 4*a+u+4 →
    let N := 4*a+2*k+2
    let z := fun w => rumorSeq 2 (4*a) w (2*k)
    let y := rumorSeq 2 (4*a) v (2*(k+1))
    N%8 = 6 → y ≠ 0 →
    (∃ w < 4*a, w%2 = 0 ∧ z w ≠ 0 ∧ z w ≠ z v) →
    (∀ w < 4*a, w%2 = 0 →
      z w = 0 ∨ 4*z w + 2 = 3*N ∨
      (v ≤ w ∧ w%8 = 6 ∧
        (4*z w = y ∨ 4*z w = y+N ∨
         4*z w + 2 = y+2*N ∨ 4*z w + 2 = y+3*N))) →
    ∃ t : Nat, rumorSeq 2 N y t = 0

theorem main : H1 → H2 → H3 → OMA.R_oeis_a177356_R1_H1_R3_H2_R1_H2_R1_H2_R1.H1 := by
  intro low mid high a v u d ha ea hv ev band hu eu _ _ before quarter _ fiber
  classical
  by_contra never
  have live (i : Nat) : rumorSeq 2 (4*a) v i ≠ 0 := fun h => never ⟨i,h⟩
  let P := fun k : Nat => ∀ w < 4*a, w%2 = 0 → rumorSeq 2 (4*a) w (2*k) ≠ 0 →
    v ≤ w ∧ w%8 = 6 ∧ rumorSeq 2 (4*a) w (2*k) = rumorSeq 2 (4*a) v (2*k)
  have ex : ∃ k, P k := by
    refine ⟨d, ?_⟩
    intro w hw ew nz
    obtain ⟨p,q,r⟩ := fiber w hw ew (fun h => nz (keep_zero h (by omega)))
    exact ⟨p,q,coincide r (by omega)⟩
  have first : P (Nat.find ex) := Nat.find_spec ex
  have pos : 0 < Nat.find ex := by
    by_contra! h
    rw [show Nat.find ex = 0 by omega] at first
    exact absurd (first 2 (by omega) (by decide) (show 2 ≠ 0 by decide)).2.1 (by decide)
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
  rw [hk] at first
  have prev : ¬ P k := Nat.find_min ex (by omega)
  let N := 4*a+2*k+2
  let z := fun w => rumorSeq 2 (4*a) w (2*k)
  let f := fun w => rumorSeq 2 (4*a) w (2*(k+1))
  let y := f v
  have ly : y ≠ 0 := live _
  have en : N%2 = 0 := by omega
  have tab (w : Nat) (hw : w < 4*a) (ew : w%2 = 0) :
      z w%2 = 0 ∧ (4*z w = f w ∨ 4*z w = f w+N ∨
        4*z w+2 = f w+2*N ∨ 4*z w+2 = f w+3*N) :=
    code (4*a) w k (by omega) (by omega) hw ew
  have shape (w : Nat) (hw : w < 4*a) (ew : w%2 = 0) :
      z w%2 = 0 ∧ ((4*z w = 0 ∨ 4*z w = N ∨ 4*z w+2 = 2*N ∨ 4*z w+2 = 3*N) ∨
      (v ≤ w ∧ w%8 = 6 ∧
        (4*z w = y ∨ 4*z w = y+N ∨ 4*z w+2 = y+2*N ∨ 4*z w+2 = y+3*N))) := by
    obtain ⟨e,t⟩ := tab w hw ew
    refine ⟨e, ?_⟩
    by_cases h : f w = 0
    · left
      simpa only [h, Nat.zero_add] using t
    obtain ⟨l,r,g⟩ := first w hw ew h
    change f w = y at g
    rw [g] at t
    exact Or.inr ⟨l,r,t⟩
  have witness : ∃ w < 4*a, w%2 = 0 ∧ z w ≠ 0 ∧ z w ≠ z v := by
    by_contra h
    apply prev
    intro w hw ew nz
    have same : z w = z v := by
      by_contra diff
      exact h ⟨w,hw,ew,nz,diff⟩
    have g : f w = y := coincide (show rumorSeq 2 (4*a) w (2*k) =
      rumorSeq 2 (4*a) v (2*k) from same) (by omega)
    exact ⟨(first w hw ew (fun h0 => ly (g.symm.trans h0))).1,
      (first w hw ew (fun h0 => ly (g.symm.trans h0))).2.1,same⟩
  have casesN : N%8 = 0 ∨ (N%8 = 2 ∧ y%8 = 6) ∨ N%8 = 6 := by
    obtain ⟨w,hw,ew,nz,diff⟩ := witness
    obtain ⟨e,p⟩ := tab w hw ew
    by_cases h : f w = 0
    · rw [h] at p
      omega
    have g : f w = y := (first w hw ew h).2.2
    rw [g] at p
    have b := tab v hv (by omega)
    exact collision N (z w) (z v) y en e b.1 diff p b.2
  have finish : ¬ ∃ t : Nat, rumorSeq 2 N y t = 0 := by
    rintro ⟨t,ht⟩
    apply live (2*(k+1)+t)
    rw [advance, show 4*a+2*(k+1) = N by omega]
    exact ht
  apply finish
  rcases casesN with h|⟨h,r⟩|h
  · apply low a v u k ha ea hv ev band hu eu before quarter h ly witness
    intro w hw ew
    obtain ⟨e,p⟩ := shape w hw ew
    change z w = 0 ∨ 4*z w = N ∨ (v ≤ w ∧ w%8 = 6 ∧
      (4*z w = y ∨ 4*z w = y+N ∨ 4*z w+2 = y+2*N ∨ 4*z w+2 = y+3*N))
    rcases p with p|p
    · omega
    · exact Or.inr (Or.inr p)
  · apply mid a v u k ha ea hv ev band hu eu before quarter h r witness
    intro w hw ew
    obtain ⟨e,p⟩ := shape w hw ew
    change z w = 0 ∨ (v ≤ w ∧ w%8 = 6 ∧
      (4*z w = y+N ∨ 4*z w+2 = y+2*N))
    rcases p with p|p
    · omega
    · right; refine ⟨p.1,p.2.1,?_⟩; have g := p.2.2; omega
  · apply high a v u k ha ea hv ev band hu eu before quarter h ly witness
    intro w hw ew
    obtain ⟨e,p⟩ := shape w hw ew
    change z w = 0 ∨ 4*z w + 2 = 3*N ∨ (v ≤ w ∧ w%8 = 6 ∧
      (4*z w = y ∨ 4*z w = y+N ∨ 4*z w+2 = y+2*N ∨ 4*z w+2 = y+3*N))
    rcases p with p|p
    · omega
    · exact Or.inr (Or.inr p)

end OMA.R_oeis_a177356_R1_H1_R3_H2_R1_H2_R1_H2_R1_H1_R1
