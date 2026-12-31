import OMAReductions.R_minimum_matchsticks_for_consecutive_squares_R3

-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Assisted by OpenAI Codex. Statement by @cenyejinxi for OEIS A294249.
-- Based on the modulo 142 proof archived at https://doi.org/10.5281/zenodo.25692732

/-!
# Reducing the matchstick lower bound to a cyclic grid

Credit: mk1over137-source, https://orcid.org/0009-0008-0270-2045. Agent-assisted.
Uses the Left to Solve statement by @cenyejinxi for the question of Vermillion and Wright.
The cyclic lower bound is an explicit hypothesis. No external computation is trusted here.
-/

namespace OMA.S_minimum_matchsticks_for_consecutive_squares
namespace Cyclic

/-- The Boolean flag distinguishes a vertical edge from a horizontal one.
The coordinates specify the initial vertex in the positive direction. -/
abbrev Key (m : ℕ) := Bool × ZMod m × ZMod m

/-- Encode an undirected unit edge by its orientation and lower or left endpoint. -/
def project (m : ℕ) : Sym2 (ℤ × ℤ) → Key m :=
  Sym2.lift ⟨fun p q => (decide (p.1 = q.1), (min p.1 q.1 : ℤ), (min p.2 q.2 : ℤ)),
    by intro p q; simp only [eq_comm (a := p.1), min_comm p.1 q.1, min_comm p.2 q.2]⟩

/-- The four sets of positively oriented edges, with both coordinates taken modulo m. -/
def square (m k : ℕ) (x y : ZMod m) : Finset (Key m) :=
  (Finset.range k).image (fun i : ℕ => (false, x + i, y)) ∪
  (Finset.range k).image (fun i : ℕ => (false, x + i, y + k)) ∪
  (Finset.range k).image (fun i : ℕ => (true, x, y + i)) ∪
  (Finset.range k).image (fun i : ℕ => (true, x + k, y + i))

theorem image_perimeter (m k : ℕ) (x y : ℤ) :
    (perimeter k x y).image (project m) = square m k x y := by
  simp [perimeter, square, Finset.image_union, Finset.image_image, Function.comp_def,
    project, hEdge, vEdge]

/-- A finite placement, with index zero unused. -/
def edges (m n : ℕ) (x y : Fin (n + 1) → ZMod m) : Finset (Key m) :=
  (Finset.Icc 1 n).biUnion fun k =>
    square m k (x (Fin.ofNat (n + 1) k)) (y (Fin.ofNat (n + 1) k))

theorem image_edges (m n : ℕ) (x y : ℕ → ℤ) :
    (edgesUsed n x y).image (project m) =
      edges m n (fun i => (x i : ZMod m)) (fun i => (y i : ZMod m)) := by
  unfold edgesUsed edges
  rw [Finset.biUnion_image]
  apply Finset.biUnion_congr rfl
  intro k hk
  have hkn : k < n + 1 := Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2
  simp [image_perimeter, Fin.ofNat, Nat.mod_eq_of_lt hkn]

/-- Lower bounds on a cyclic grid transfer to arbitrary integer coordinates. -/
theorem lower {m n b : ℕ}
    (h : ∀ x y : Fin (n + 1) → ZMod m, b ≤ (edges m n x y).card) : b ≤ a n := by
  have hx : {c : ℕ | ∃ x y : ℕ → ℤ, (edgesUsed n x y).card = c}.Nonempty :=
    ⟨_, fun _ => 0, fun _ => 0, rfl⟩
  obtain ⟨x, y, e⟩ := Nat.sInf_mem hx
  change (edgesUsed n x y).card = a n at e
  rw [← e]
  have h' := h (fun i => (x i : ZMod m)) (fun i => (y i : ZMod m))
  rw [← image_edges] at h'
  exact h'.trans Finset.card_image_le

end Cyclic
end OMA.S_minimum_matchsticks_for_consecutive_squares

/-!
# Cyclic support bounds for consecutive squares

Credit: mk1over137-source https://orcid.org/0009-0008-0270-2045 with Codex assistance.
The target definitions are from @cenyejinxi's statement for OEIS A294249.
-/

namespace OMA.S_minimum_matchsticks_for_consecutive_squares.Cyclic

variable {m : ℕ} [NeZero m]

/-- A grid contains one square of every required length. -/
def Full (n : ℕ) (E : Finset (Key m)) : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ n → ∃ x y : ZMod m, square m k x y ⊆ E

/-- For a vertical side use the x coordinate. For a horizontal side use y. -/
def coord (b : Bool) (e : Key m) : ZMod m :=
  if b then e.2.1 else e.2.2

/-- Count distinct occupied unit edges in a given direction. -/
def cost (b : Bool) (E : Finset (Key m)) : ℕ :=
  (E.filter (fun e => e.1 = b)).card

/-- Lines already used in a given direction. -/
def active (b : Bool) (E : Finset (Key m)) : Finset (ZMod m) :=
  (E.filter (fun e => e.1 = b)).image (coord b)

/-- Free marks S and weights for other marks cover each required distance k. -/
def Covers (n : ℕ) (S : Finset (ZMod m)) (w : ZMod m → ℕ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ n → ∃ x : ZMod m,
    (x ∈ S ∨ k ≤ w x) ∧ (x + k ∈ S ∨ k ≤ w (x + k))

/-- An admissible lower bound on the cost of unused lines. -/
def Bound (n : ℕ) (S : Finset (ZMod m)) (d : ℕ) : Prop :=
  ∀ w : ZMod m → ℕ, Covers n S w → d ≤ ∑ x ∈ Sᶜ, w x

end OMA.S_minimum_matchsticks_for_consecutive_squares.Cyclic

/-!
# Counting unit edges on supporting lines

Credit: mk1over137-source https://orcid.org/0009-0008-0270-2045 with Codex assistance.
Uses @cenyejinxi's statement for OEIS A294249 and the row-count idea discussed by @Harry-Jing.
-/

namespace OMA.S_minimum_matchsticks_for_consecutive_squares.Cyclic

variable {m : ℕ}

/-- Vertical and horizontal edges partition the layout. -/
theorem cost_total (E : Finset (Key m)) : cost true E + cost false E = E.card := by
  simpa [cost] using Finset.card_filter_add_card_filter_not (s := E) (fun e => e.1 = true)

/-- Parameterize the side at transverse coordinate u, starting at v. -/
private def sideEdge (b : Bool) (u v : ZMod m) (i : ℕ) : Key m :=
  if b then (true, u, v + i) else (false, v + i, u)

/-- A side has k distinct unit edges even when it wraps around the grid. -/
private theorem side_count {k : ℕ} {E : Finset (Key m)}
    (b : Bool) (u v : ZMod m) (hk : k ≤ m)
    (h : (Finset.range k).image (sideEdge b u v) ⊆ E) :
    k ≤ ((E.filter (fun e => e.1 = b)).filter (fun e => coord b e = u)).card := by
  apply Finset.le_card_of_inj_on_range (sideEdge b u v)
  · intro i hi
    have he := h (Finset.mem_image_of_mem (sideEdge b u v) (Finset.mem_range.mpr hi))
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨he, ?_⟩, ?_⟩ <;> cases b <;> rfl
  · intro i hi j hj hij
    have heq : (i : ZMod m) = j := by cases b <;> simpa [sideEdge] using hij
    simpa only [ZMod.val_natCast_of_lt (hi.trans_le hk),
      ZMod.val_natCast_of_lt (hj.trans_le hk)] using congrArg ZMod.val heq


end OMA.S_minimum_matchsticks_for_consecutive_squares.Cyclic

open OMA.S_minimum_matchsticks_for_consecutive_squares.Cyclic

theorem OMA.solution : OMA.R_minimum_matchsticks_for_consecutive_squares_R3.H4 := by
  intro E h b
  let F := E.filter (fun e => e.1 = b)
  refine ⟨fun u => (F.filter (fun e => coord b e = u)).card, ?_, ?_⟩
  · intro k hk hkn
    obtain ⟨x, y, hs⟩ := h k hk hkn
    simp only [Finset.union_subset_iff] at hs
    have hkm : k ≤ 142 := hkn.trans (by decide)
    cases b
    · exact ⟨y, side_count false y x hkm hs.1.1.1,
        side_count false (y + (k : ZMod 142)) x hkm hs.1.1.2⟩
    · exact ⟨x, side_count true x y hkm hs.1.2,
        side_count true (x + (k : ZMod 142)) y hkm hs.2⟩
  · rw [Finset.sum_card_fiberwise_eq_card_filter]
    simp [F]
