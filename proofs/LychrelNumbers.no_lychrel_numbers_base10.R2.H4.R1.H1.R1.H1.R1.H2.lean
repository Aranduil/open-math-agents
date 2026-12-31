import OMAReductions.R_LychrelNumbers_no_lychrel_numbers_base10_R2_H4_R1_H1_R1_H1_R1

-- Problem: LychrelNumbers.no_lychrel_numbers_base10.R2.H4.R1.H1.R1.H1.R1.H2
-- Credit: @parton69
-- Uses: @sturdy4days (zero-one mask), @perturbedmuffin (no-carry argument in R2)
-- Source: https://lefttosolve.com/r/175277

/- Factor 11 from the columns. For the mask t, the two terms in
   11 times its value have digit lists 0 :: t and t ++ [0].
   They are reversals of one another, and their sum has no carry. -/
private theorem mask_value (s : List ℕ) (h : ∀ a ∈ s, a = 0 ∨ a = 11) :
    Nat.ofDigits 10 s = 11 * Nat.ofDigits 10 (s.map (fun d => d / 11)) := by
  induction s with
  | nil => simp
  | cons a t ih =>
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    rw [List.map_cons, Nat.ofDigits_cons, ht, Nat.ofDigits_cons]
    rcases h a (by simp) with rfl | rfl <;> norm_num <;> ring

private theorem column_bound (a b : List ℕ) (ha : ∀ x ∈ a, x ≤ 1) (hb : ∀ x ∈ b, x ≤ 1) :
    ∀ d ∈ List.zipWith (· + ·) a b, d < 10 := by
  induction a generalizing b with
  | nil => simp
  | cons x xs ih =>
    cases b with
    | nil => simp
    | cons y ys =>
      intro d hd
      rw [List.zipWith_cons_cons, List.mem_cons] at hd
      rcases hd with rfl | hm
      · have hx := ha x (by simp)
        have hy := hb y (by simp)
        omega
      · exact ih ys (fun i hi => ha i (List.mem_cons_of_mem _ hi))
          (fun i hi => hb i (List.mem_cons_of_mem _ hi)) d hm

theorem OMA.solution : OMA.R_LychrelNumbers_no_lychrel_numbers_base10_R2_H4_R1_H1_R1_H1_R1.H2 := by
  intro s hs hhead hallowed
  let t := s.map (fun d => d / 11)
  have ht : t.reverse = t := by
    dsimp only [t]
    rw [← List.map_reverse, hs]
  have ht1 : t.head? = some 1 := by
    dsimp only [t]
    rw [List.head?_map, hhead] <;> rfl
  have hb : ∀ d ∈ t, d ≤ 1 := by
    intro d hd
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hd
    rcases hallowed x hx with rfl | rfl <;> decide
  let z := List.zipWith (· + ·) (0 :: t) (t ++ [0])
  have len : (0 :: t).length = (t ++ [0]).length := by simp
  have hz : z.reverse = z := by
    dsimp only [z]
    rw [List.reverse_zipWith len, List.reverse_cons, List.reverse_append, ht]
    exact List.zipWith_comm_of_comm Nat.add_comm
  have hsum : Nat.ofDigits 10 z = Nat.ofDigits 10 s := by
    dsimp only [z]
    rw [← Nat.ofDigits_add_ofDigits_eq_ofDigits_zipWith_of_length_eq (b := 10) len,
        Nat.ofDigits_cons, Nat.ofDigits_append_zero, mask_value s hallowed]
    change 0 + 10 * Nat.ofDigits 10 t + Nat.ofDigits 10 t = 11 * Nat.ofDigits 10 t
    ring
  have hdigit : ∀ d ∈ z, d < 10 := by
    apply column_bound (0 :: t) (t ++ [0])
    · intro d hd
      rcases List.mem_cons.mp hd with rfl | h
      · exact Nat.zero_le _
      · exact hb d h
    · intro d hd
      rcases List.mem_append.mp hd with h | h
      · exact hb d h
      · simp at h
        omega
  have hfirst : z.head? = some 1 := by
    have hne : t ≠ [] := by
      intro he
      simp [he] at ht1
    obtain ⟨a, u, hu⟩ := List.exists_cons_of_ne_nil hne
    have ha : a = 1 := by simpa [hu] using ht1
    dsimp only [z]
    rw [hu, ha] <;> rfl
  have hlast (h : z ≠ []) : z.getLast h ≠ 0 := by
    have he : z.getLast? = some 1 := by rw [← List.head?_reverse, hz, hfirst]
    rw [List.getLast?_eq_getLast_of_ne_nil h, Option.some.injEq] at he
    omega
  rw [← hsum, Nat.digits_ofDigits 10 (by decide) z hdigit hlast, hz]
