import OMAStatements.S_mo_125488

open OMA.S_mo_125488

def adj (p q : Fin 4 × Fin 4) : Bool :=
  (p.1 == q.1 && ((p.2 : ℕ) + 1 == (q.2 : ℕ) || (q.2 : ℕ) + 1 == (p.2 : ℕ))) ||
    (p.2 == q.2 && ((p.1 : ℕ) + 1 == (q.1 : ℕ) || (q.1 : ℕ) + 1 == (p.1 : ℕ)))

def vert (a : Fin 16 → Fin 4 × Fin 4) : ℕ :=
  (Finset.univ.filter (fun k : Fin 16 => (a k).1 ≠ (a (k + 1)).1)).card

def horiz (a : Fin 16 → Fin 4 × Fin 4) : ℕ :=
  (Finset.univ.filter (fun k : Fin 16 => (a k).2 ≠ (a (k + 1)).2)).card

lemma adj_imp (p q : Fin 4 × Fin 4) (h : Adj p q) : adj p q = true := by
  unfold Adj at h
  unfold adj
  rcases h with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩ <;> simp [h1, h2]


abbrev Cell := Fin 4 × Fin 4

-- The path is stored backwards. Search only unused neighbours,
-- and compare the two step counts only when the path closes.
def path (xs : List Cell) (i : Fin 16) := xs.getD (15 - i.val) (0, 0)

def search : ℕ → Cell → List Cell → Bool
  | 0, p, xs => !adj p (0, 0) || decide (vert (path xs) ≠ horiz (path xs))
  | k+1, p, xs => (List.finRange 4).all fun r =>
      (List.finRange 4).all fun c =>
        !adj p (r,c) || xs.contains (r,c) || search k (r,c) ((r,c) :: xs)

lemma step {k p xs q} (h : search (k+1) p xs = true)
    (ha : adj p q = true) (hn : q ∉ xs) : search k q (q :: xs) = true := by
  rcases q with ⟨r,c⟩
  rw [search, List.all_eq_true] at h
  simpa [ha, hn] using List.all_eq_true.mp (h r (by simp)) c (by simp)

set_option maxHeartbeats 2000000 in
lemma checked : search 15 (0,0) [(0,0)] = true := by decide +kernel

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_125488.main) := by
  intro all
  obtain ⟨c, ⟨hbij, hadj⟩, hbal⟩ := all 2 (by decide) (by decide)
  change Fin 16 → Fin 4 × Fin 4 at c
  obtain ⟨j, hj⟩ := hbij.2 (0, 0)
  have hrot : ∀ i : Fin 16, finRotate 16 i = i + 1 := fun i => finRotate_apply i
  set a : Fin 16 → Fin 4 × Fin 4 := fun k => c (j + k) with ha_def
  have ha : ∀ k : Fin 16, adj (a k) (a (k + 1)) = true := by
    intro k
    apply adj_imp
    have := hadj (j + k)
    rw [hrot, add_assoc] at this
    exact this
  have inj : Function.Injective a := fun _ _ h => add_left_cancel (hbij.1 h)
  have h00 : a 0 = (0, 0) := by simp [a, hj]
  have h : search 15 (a 0) [a 0] = true := by rw [h00]; exact checked
  iterate 15
    replace h := step h (ha _) (by simp only [List.mem_cons, List.not_mem_nil, inj.eq_iff]; decide)
  rw [search] at h
  have last : adj (a 15) (0,0) = true := by rw [← h00]; exact ha 15
  have hp : path [a 15, a 14, a 13, a 12, a 11, a 10, a 9, a 8, a 7, a 6, a 5, a 4, a 3, a 2, a 1, a 0] = a := by
    funext i
    fin_cases i <;> rfl
  erw [last, hp] at h
  simp at h
  apply h
  simp only [verticalCount, horizontalCount, finRotate_apply] at hbal
  change vert c = horiz c at hbal
  simp only [vert, horiz, Finset.card_filter] at hbal ⊢
  rw [← Equiv.sum_comp (Equiv.addLeft j), ← Equiv.sum_comp (Equiv.addLeft j)
    (fun i => if (c i).2 ≠ (c (i+1)).2 then (1 : ℕ) else 0)] at hbal
  simpa [a, add_assoc] using hbal
