import OMAReductions.R_oeis_a185101_R1_H1_R1_H2_R1

-- Credit: @PythonProgrammer77
-- Source: https://oeis.org/A185101
namespace OMA.NoncompositePairs

local instance (priority := 1100) (n : ℕ) : Decidable n.Prime := Nat.decidablePrime' n

/-- Smaller summands in the distinct odd prime pairs for an even total. -/
def pairs (m : ℕ) : List ℕ :=
  (List.range (m / 2)).filter fun p => decide
    (p % 2 = 1 ∧ (m-p) % 2 = 1 ∧ p.Prime ∧ (m-p).Prime)

def options (m : ℕ) : List ℕ := pairs m ++ pairs (m-2)

theorem sound {m p : ℕ} (h : p ∈ pairs m) :
    p < m / 2 ∧ p % 2 = 1 ∧ (m-p) % 2 = 1 ∧ p.Prime ∧ (m-p).Prime := by
  obtain ⟨hl,hp⟩ := List.mem_filter.mp h
  exact ⟨List.mem_range.mp hl, of_decide_eq_true hp⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem counts (m : ℕ) (lo : 304 < m) (hi : m ≤ 608) (ev : m % 2 = 0) :
    6 ≤ (pairs m).length ∧ 6 ≤ (pairs (m-2)).length ∧ 16 ≤ (options m).length ∧
    (options m).any (fun p => decide (p ≤ 17)) = true := by
  have tab : ∀ i : Fin 152, let x := 306 + 2*i.val;
      6 ≤ (pairs x).length ∧ 6 ≤ (pairs (x-2)).length ∧ 16 ≤ (options x).length ∧
      (options x).any (fun p => decide (p ≤ 17)) = true := by
    decide +kernel
  have ht := tab ⟨m/2-153, by omega⟩
  dsimp only at ht
  rwa [show 306 + 2 * (m / 2 - 153) = m by omega] at ht

theorem sharp : (pairs 326).length = 6 ∧ (options 328).length = 16 ∧
    (options 542).any (fun p => decide (p < 17)) = false := by
  decide +kernel

theorem small (m : ℕ) (lo : 304 < m) (hi : m ≤ 608) (ev : m % 2 = 0) :
    ∃ p q : ℕ, p ≤ 17 ∧ p < q ∧ p % 2 = 1 ∧ q % 2 = 1 ∧
      p.Prime ∧ q.Prime ∧ (m = p + q ∨ m = 2 + p + q) := by
  obtain ⟨p,h,hle⟩ := List.any_eq_true.mp (counts m lo hi ev).2.2.2
  rcases List.mem_append.mp h with hp | hp
  · obtain ⟨hl,ha,hb,hc,hd⟩ := sound hp
    exact ⟨p,m-p,of_decide_eq_true hle,by omega,ha,hb,hc,hd,.inl (by omega)⟩
  · obtain ⟨hl,ha,hb,hc,hd⟩ := sound hp
    exact ⟨p,m-2-p,of_decide_eq_true hle,by omega,ha,hb,hc,hd,.inr (by omega)⟩

end OMA.NoncompositePairs

theorem OMA.solution : OMA.R_oeis_a185101_R1_H1_R1_H2_R1.H1 := by
  intro m lo hi ev
  obtain ⟨p,q,_,lt,op,oq,hp,hq,s⟩ := OMA.NoncompositePairs.small m lo hi ev
  exact ⟨p,q,lt,op,oq,.inr hp,.inr hq,s⟩
