import OMAStatements.S_mo_245644

open OMA.S_mo_245644 in
theorem OMA.solution : type_of% @OMA.S_mo_245644.main := by
  intro C mem pair h n m p φ
  choose I _ using h.b2
  choose N _ using h.b3
  choose D _ using h.b4
  choose F _ using h.b5
  choose R _ using h.b6
  choose Q _ using h.b7
  obtain ⟨A,_⟩ := h.b1
  obtain ⟨E,_⟩ : ∃ E, ∀ x y, mem (orderedPair pair x y).1 E ↔ x = y := by
    refine ⟨N (D (I (Q (F A)) (N (R (F A))))), fun x y => ?_⟩
    simp [*]
    exact ⟨fun H => by simpa [h.pairing, eq_comm] using (H _ · (pair x x).2), fun e _ a _ => e ▸ a⟩
  have B : ∀ G n (i : Fin (n+1)), ∃ H, ∀ x y,
      mem (orderedPair pair (tuple pair n x) y).1 H ↔ mem (orderedPair pair (x i) y).1 G := by
    intro G n
    induction n with
    | zero => exact fun ⟨0,_⟩ => ⟨G, fun _ _ => .rfl⟩
    | succ n ih =>
      exact Fin.lastCases ⟨R (F G), by simp [tuple, *]⟩ fun j => (ih j).elim fun H _ => ⟨Q (F H), by simp [tuple, *]⟩
  choose B _ using B
  have c : ∀ G n (i j : Fin (n+1)), ∃ H, ∀ x, mem (tuple pair n x).1 H ↔ mem (orderedPair pair (x i) (x j)).1 G :=
    fun G n i j => ⟨D (I (B G n i) (B E n j)), by simp [*]⟩
  have q : ∀ G n x, mem (tuple pair n x).1 (D G) ↔ ∃ y, mem (tuple pair (n+1) (Fin.snoc x y)).1 G := by
    simp [*, tuple]
  have k : ∀ P, ∃ G, ∀ z : S mem, mem z.1 G ↔ P := fun P => by
    by_cases P
    exacts [⟨N (I A (N A)), by simp [*]⟩, ⟨I A (N A), by simp [*]⟩]
  have s : ∀ a, ∃ G, ∀ z : S mem, mem z.1 G ↔ z.1 = a := fun a => by
    by_cases ha : IsSet mem a
    exacts [⟨(pair ⟨a,ha⟩ ⟨a,ha⟩).1, by simp [h.pairing, Subtype.ext_iff]⟩,
      ⟨I A (N A), fun z => by simp [*]; exact fun e => ha (e ▸ z.2)⟩]
  choose T _ using s
  induction φ with
  | @member n i j =>
    obtain i | i := i <;> obtain j | j := j <;> simp [realize, value]
    · simpa [*] using c A _ i j
    · simpa [*] using c (F (p j)) _ i i
    · obtain ⟨G,_⟩ := c (F (T (p i))) (n+1) (.last _) (.last _)
      obtain ⟨H,_⟩ := c A _ (.last _) j.castSucc
      refine ⟨D (I G H), fun x => (q _ _ x).trans ?_⟩
      simp [*]
      exact (⟨_,·⟩)
    · exact (k _).imp fun _ g _ => g _
  | equal i j =>
    obtain i | i := i <;> obtain j | j := j <;> simp [realize, value]
    · simpa [*, Subtype.ext_iff] using c E _ i j
    · simpa [*] using c (F (T (p j))) _ i i
    · simpa [*, eq_comm] using c (F (T (p i))) _ j j
    · exact (k _).imp fun _ g _ => g _
  | neg _ ih => exact ih.elim fun G _ => ⟨N G, by simp [*, realize]⟩
  | conj _ _ a b => exact a.elim fun G _ => b.elim fun H _ => ⟨I G H, by simp [*, realize]⟩
  | existsSet _ ih => exact ih.elim fun G g => ⟨D G, fun x => (q _ _ x).trans (exists_congr fun _ => g _)⟩
