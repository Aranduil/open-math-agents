import OMAStatements.S_arxiv_2009_12189

open OMA.S_arxiv_2009_12189

-- Glue three copies of a 14-vertex graph along the edges of a triangle.
private def vertex (g i : ℕ) : ℕ :=
  if i < 2 then (g+i)%3 else 1+12*g+i

private def points : Array Point := #[
  (0,1), (125,24), (99,51), (106,5), (148,0), (128,19), (127,16), (127,15),
  (133,2), (140,4), (111,7), (125,22), (116,11), (121,10), (131,6), (106,43),
  (77,27), (98,46), (98,42), (88,31), (117,28), (83,31), (105,38), (99,49),
  (101,39), (94,37), (112,32), (75,75), (92,53), (86,55), (82,60), (78,63),
  (75,71), (80,64), (68,66), (56,54), (63,58), (66,62), (74,68)]

private def links : List Edge := [
  (0,1), (0,2), (0,3), (0,7), (1,2), (1,3), (1,10), (2,7), (2,9),
  (2,10), (2,13), (3,4), (3,7), (3,8), (3,10), (4,5), (4,8), (4,10),
  (4,11), (5,6), (5,8), (5,11), (5,12), (6,7), (6,8), (6,12), (6,13),
  (7,8), (7,13), (9,10), (9,11), (9,12), (9,13), (10,11), (11,12), (12,13)]

private def edges : List Edge :=
  [0,1,2].flatMap fun g => links.map fun (i,j) =>
    (min (vertex g i) (vertex g j), max (vertex g i) (vertex g j))

private def cycles : List (List ℕ) := [
  [7,2,13], [4,3,8], [6,5,12], [10,9,11], [2,0,1],
  [7,6,8], [12,9,13], [5,4,11], [3,1,10], [3,0,7],
  [9,2,10], [10,4,11], [6,5,8], [11,5,12], [12,6,13],
  [11,9,12], [5,4,8], [7,6,13], [9,2,13], [4,3,10],
  [7,3,8], [2,0,3,10], [2,1,3,7], [3,0,1], [7,0,1,10,4,8],
  [7,0,1,10,9,13], [7,2,10,3], [7,0,1,10,4,5,6], [7,0,1,10,4,5,12,13], [7,0,1,10,9,12,5,8],
  [7,0,1,10,9,12,6], [7,0,1,10,11,5,8], [7,0,1,10,11,12,13], [7,2,9,11,4,3], [7,2,9,11,5,6],
  [7,2,9,12,5,4,3], [7,2,9,12,6], [10,2,13,6,5,11], [10,2,13,6,8,3], [10,2,13,12,5,8,3],
  [10,2,13,12,11], [4,3,7,6,5], [4,3,7,6,12,11], [8,3,10,11,5], [8,3,10,11,12,6],
  [5,4,10,9,12], [5,4,10,9,13,6], [8,4,10,9,12,6], [8,4,10,9,13,6], [8,4,11,9,13,6],
  [8,4,11,9,13,7], [8,4,11,12,13,7], [8,5,11,9,13,7], [8,5,12,13,7]]

private def weight (n : ℕ) (s : ℕ → Bool) :=
  ((List.range n).map fun i => (s i).toNat).sum

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
section

-- A forest takes at most six internal vertices, and at most five if
-- both ends of the shared edge are present.
private theorem gadget (s : ℕ → Bool) :
    (cycles.all fun c => !(c.all s)) = true →
    weight 14 s ≤ 6 + (s 0 || s 1).toNat := by
  simp only [cycles, List.all_cons, List.all_nil, Bool.and_true, weight,
    List.range_succ, List.range_zero, List.map_append, List.map_singleton,
    List.map_nil, List.sum_append, List.sum_singleton, List.sum_nil, zero_add]
  generalize s 0 = a, s 1 = b, s 2 = c, s 3 = d, s 4 = e, s 5 = f, s 6 = g,
    s 7 = h, s 8 = i, s 9 = j, s 10 = k, s 11 = l, s 12 = m, s 13 = n
  revert d e f g h i j k l m n
  cases a <;> cases b <;> cases c <;> decide +kernel

private theorem plane : drawing points edges = true := by decide +kernel

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2009_12189.main) := by
  intro h
  obtain ⟨s, hf, hw⟩ := (h points edges plane).1 (List.range 39)
    (fun _ hi => List.mem_range.mp hi)
  have localBound (g : ℕ)
      (cert : (cycles.all fun c => cycle edges (c.map (vertex g))) = true) :
      weight 14 (s ∘ vertex g) ≤ 6 + (s (vertex g 0) || s (vertex g 1)).toNat := by
    apply gadget
    refine List.all_eq_true.mpr fun c hc => ?_
    simpa [List.all_map] using hf _ (List.all_eq_true.mp cert c hc)
  have h0 := localBound 0 (by decide +kernel)
  have h1 := localBound 1 (by decide +kernel)
  have h2 := localBound 2 (by decide +kernel)
  norm_num [weight, vertex, List.range_succ] at h0 h1 h2 hw
  cases e0 : s 0 <;> cases e1 : s 1 <;> cases e2 : s 2 <;>
    simp [e0, e1, e2] at h0 h1 h2 hw <;> omega
end
