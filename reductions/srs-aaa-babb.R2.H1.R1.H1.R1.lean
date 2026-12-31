import OMAReductions.R_srs_aaa_babb_R2_H1_R1

-- Reduction srs-aaa-babb.R2.H1.R1.H1.R1 of step srs-aaa-babb.R2.H1.R1.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_srs_aaa_babb_R2_H1_R1_H1_R1

/- Separate flat and nested excursions in the prefix system of
   @PythonProgrammer77. Number a-runs by the number of b's to their
   right. An ordinary split is labelled by its consumed run. A prefix
   move is labelled by the new b-count minus one.

   C i keeps, in time order, just the events labelled i-1, i, i+1,
   recoded as 0, 1, 2. At i = 0 it is empty. Passing from C (i+1)
   to C i needs only the residue of run i. T d u v reads u and writes
   v, starting and ending at d. Reading 2 or writing 0 increments the
   residue modulo three. Reading 0 or 1 tests it and resets it.

   P propagates upwards from the empty cut. At minimum b-count m we
   meet the upper language Q at C (m-1). Two zero-to-zero transitions
   from the empty word suffice for ordinary intervals. A matched rise
   and fall enclose one transition on the inner interval, with an extra
   2 at the start and 1 at the end. Thus the two sides can be studied
   entirely as languages of three letters. -/

/-- The flag records a pair. Only unflagged words may be wrapped,
    so the upper language needed here is regular. -/
def H1 : Prop :=
  let T := fun (d : ℕ) (u v : List ℕ) =>
    ∀ R : ℕ → List ℕ → List ℕ → Prop, R d [] [] →
      (∀ i x y, R i x y → R ((i+1)%3) (x++[2]) y ∧ R ((i+1)%3) x (y++[0])) →
      (∀ x y, R 1 x y → R 0 (x++[0]) (y++[1])) →
      (∀ x y, R 0 x y → R 0 (x++[1]) (y++[2])) → R d u v
  ∃ (P : List ℕ → Prop) (Q : Bool → List ℕ → Prop),
    P [] ∧ (∀ d u v, d < 3 → T d u v → P v → P u) ∧
    (∀ x y, T 0 [] x → T 0 x y → Q false y) ∧
    (∀ a b x y, Q a x → Q b y → Q (a || b) (x++y)) ∧
    (∀ x y, Q false x → T 0 x y → Q true (2 :: y ++ [1])) ∧
    ∀ w, Q true w → ¬ P w

/-- The flag records nesting. A 2 in the interior witnesses another
    rise. Only words with nesting require exclusion in this part. -/
def H2 : Prop :=
  let T := fun (d : ℕ) (u v : List ℕ) =>
    ∀ R : ℕ → List ℕ → List ℕ → Prop, R d [] [] →
      (∀ i x y, R i x y → R ((i+1)%3) (x++[2]) y ∧ R ((i+1)%3) x (y++[0])) →
      (∀ x y, R 1 x y → R 0 (x++[0]) (y++[1])) →
      (∀ x y, R 0 x y → R 0 (x++[1]) (y++[2])) → R d u v
  ∃ (P : List ℕ → Prop) (Q : Bool → List ℕ → Prop),
    P [] ∧ (∀ d u v, d < 3 → T d u v → P v → P u) ∧
    (∀ x y, T 0 [] x → T 0 x y → Q false y) ∧
    (∀ a b x y, Q a x → Q b y → Q (a || b) (x++y)) ∧
    (∀ a x y, Q a x → T 0 x y → Q (decide (2 ∈ x)) (2 :: y ++ [1])) ∧
    ∀ w, Q true w → ¬ P w

open OMA.S_srs_aaa_babb Relation

set_option maxHeartbeats 700000 in
private lemma separate (one : H1) (nested : H2) :
    let T := fun (d : ℕ) (u v : List ℕ) =>
      ∀ R : ℕ → List ℕ → List ℕ → Prop, R d [] [] →
        (∀ i x y, R i x y → R ((i+1)%3) (x++[2]) y ∧ R ((i+1)%3) x (y++[0])) →
        (∀ x y, R 1 x y → R 0 (x++[0]) (y++[1])) →
        (∀ x y, R 0 x y → R 0 (x++[1]) (y++[2])) → R d u v
    ∃ P Q : List ℕ → Prop,
      P [] ∧ (∀ d u v, d < 3 → T d u v → P v → P u) ∧
      (∀ x y, T 0 [] x → T 0 x y → Q y) ∧
      (∀ x y, Q x → Q y → Q (x++y)) ∧
      (∀ x y, Q x → T 0 x y → Q (2 :: y ++ [1])) ∧
      ∀ w, 2 ∈ w → Q w → ¬ P w := by
  obtain ⟨P,F,p0,pUp,f0,fcat,fpair,fno⟩ := one
  obtain ⟨R,G,r0,rUp,g0,gcat,gpair,gno⟩ := nested
  refine ⟨fun w => P w ∧ R w, fun w =>
    (G true w ∧ 2 ∈ w) ∨ (G false w ∧ F (decide (2 ∈ w)) w),
    ⟨p0,r0⟩, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun d u v h t hpr => ⟨pUp d u v h t hpr.1, rUp d u v h t hpr.2⟩
  · intro x y t s
    have hx : ∀ a ∈ x, a = 0 := by
      have b := t (fun _ u v => u = [] → ∀ a ∈ v, a = 0)
        (by simp) (by
          intro i u v h
          refine ⟨by simp, ?_⟩
          intro he a ha
          rcases List.mem_append.mp ha with h1|h2
          · exact h he a h1
          · simpa using h2) (by intro u v h; simp) (by intro u v h; simp)
      exact b rfl
    have hy : 2 ∉ y := by
      have b := s (fun _ u v => (∀ a ∈ u, a = 0) → 2 ∉ v)
        (by simp) (by
          intro i u v h
          refine ⟨by simp, ?_⟩
          intro hu
          simp [h hu]) (by
          intro u v h hu
          have b := h (fun a ha => hu a (List.mem_append_left _ ha))
          simp [b]) (by
          intro u v _ hu
          have h := hu 1 (by simp)
          contradiction)
      exact b hx
    exact Or.inr ⟨g0 x y t s, by simpa [hy] using f0 x y t s⟩
  · rintro x y (⟨a,h⟩|⟨a,h⟩) (⟨b,k⟩|⟨b,k⟩)
    · exact Or.inl ⟨gcat _ _ x y a b, List.mem_append_left _ h⟩
    · exact Or.inl ⟨gcat _ _ x y a b, List.mem_append_left _ h⟩
    · exact Or.inl ⟨gcat _ _ x y a b, List.mem_append_right _ k⟩
    · exact Or.inr ⟨gcat _ _ x y a b, by simpa using fcat _ _ x y h k⟩
  · rintro x y (⟨a,h⟩|⟨a,h⟩) t
    · exact Or.inl ⟨by simpa [h] using gpair _ x y a t, by simp⟩
    · by_cases hx : 2 ∈ x
      · exact Or.inl ⟨by simpa [hx] using gpair _ x y a t, by simp⟩
      · simp [hx] at h
        exact Or.inr ⟨by simpa [hx] using gpair _ x y a t, by simpa using fpair x y h t⟩
  · rintro w hw (⟨g,_⟩|⟨_,f⟩) ⟨p,r⟩
    · exact gno w g r
    · simp [hw] at f
      exact fno w f p

private lemma walk_bounds {E : ℕ → (ℕ × (ℕ → ℕ)) → (ℕ × (ℕ → ℕ)) → Prop}
    {W : ℕ → List ℕ → (ℕ × (ℕ → ℕ)) → (ℕ × (ℕ → ℕ)) → Prop}
    (nil : ∀ m x y, W m [] x y ↔ m ≤ x.1 ∧ x = y)
    (cons : ∀ m j l x y, W m (j::l) x y ↔ m ≤ x.1 ∧ ∃ z, E j x z ∧ W m l z y)
    {m l x y} (p : W m l x y) : m ≤ x.1 ∧ m ≤ y.1 := by
  induction l generalizing x with
  | nil =>
    obtain ⟨h,rfl⟩ := (nil ..).mp p
    exact ⟨h,h⟩
  | cons j l ih =>
    obtain ⟨h,z,_,q⟩ := (cons ..).mp p
    exact ⟨h,(ih q).2⟩

private lemma cat {E : ℕ → (ℕ × (ℕ → ℕ)) → (ℕ × (ℕ → ℕ)) → Prop}
    {W : ℕ → List ℕ → (ℕ × (ℕ → ℕ)) → (ℕ × (ℕ → ℕ)) → Prop}
    (nil : ∀ m x y, W m [] x y ↔ m ≤ x.1 ∧ x = y)
    (cons : ∀ m j l x y, W m (j::l) x y ↔ m ≤ x.1 ∧ ∃ z, E j x z ∧ W m l z y)
    {m l r x y z} (p : W m l x y) (q : W m r y z) : W m (l++r) x z := by
  induction l generalizing x with
  | nil =>
    obtain ⟨_,rfl⟩ := (nil ..).mp p
    exact q
  | cons j l ih =>
    obtain ⟨h,u,e,w⟩ := (cons ..).mp p
    exact (cons ..).mpr ⟨h,u,e,ih w⟩

private lemma floor_le {E : ℕ → (ℕ × (ℕ → ℕ)) → (ℕ × (ℕ → ℕ)) → Prop}
    {W : ℕ → List ℕ → (ℕ × (ℕ → ℕ)) → (ℕ × (ℕ → ℕ)) → Prop}
    (nil : ∀ m x y, W m [] x y ↔ m ≤ x.1 ∧ x = y)
    (cons : ∀ m j l x y, W m (j::l) x y ↔ m ≤ x.1 ∧ ∃ z, E j x z ∧ W m l z y)
    {m n l x y} (mn : m ≤ n) (p : W n l x y) : W m l x y := by
  induction l generalizing x with
  | nil =>
    obtain ⟨h,rfl⟩ := (nil ..).mp p
    exact (nil ..).mpr ⟨mn.trans h,rfl⟩
  | cons j l ih =>
    obtain ⟨h,u,e,w⟩ := (cons ..).mp p
    exact (cons ..).mpr ⟨mn.trans h,u,e,ih w⟩

private lemma lowest {E : ℕ → (ℕ × (ℕ → ℕ)) → (ℕ × (ℕ → ℕ)) → Prop}
    {W : ℕ → List ℕ → (ℕ × (ℕ → ℕ)) → (ℕ × (ℕ → ℕ)) → Prop}
    (nil : ∀ m x y, W m [] x y ↔ m ≤ x.1 ∧ x = y)
    (cons : ∀ m j l x y, W m (j::l) x y ↔ m ≤ x.1 ∧ ∃ z, E j x z ∧ W m l z y)
    (ed : ∀ {j x y}, E j x y → 2 ≤ j ∧
      ((j < x.1 ∧ y.1 = x.1 ∧ x.2 j = 1 ∧ x.2 (j-1) = 0 ∧
        ∀ k, y.2 k = if k = j then 0 else if k = j+1 ∨ k+2 = j then
          (x.2 k + 1) % 3 else x.2 k) ∨
       ((x.1 = j ∨ x.1 = j+2) ∧ y.1 = j+1 ∧
        (∀ k, j ≤ k+1 → x.2 k = 0 ∧ y.2 k = 0) ∧
        ∀ k, y.2 k = if k+2 = j then (x.2 k + 1) % 3 else x.2 k)))
    {l x y} (p : W 0 l x y) :
    ∃ u v z, l = u ++ v ∧ W z.1 u x z ∧ W z.1 v z y ∧
      (z = x ∨ ∀ k, z.1 ≤ k+2 → z.2 k = 0) := by
  induction l generalizing x with
  | nil =>
    obtain ⟨_,rfl⟩ := (nil ..).mp p
    have h := (nil x.1 x x).mpr ⟨le_rfl,rfl⟩
    exact ⟨[],[],x,rfl,h,h,Or.inl rfl⟩
  | cons j l ih =>
    obtain ⟨_,a,e,q⟩ := (cons ..).mp p
    obtain ⟨u,v,z,rfl,s,t,hz⟩ := ih q
    by_cases h : z.1 < x.1
    · refine ⟨j::u,v,z,rfl,(cons ..).mpr ⟨h.le,a,e,s⟩,t,Or.inr ?_⟩
      rcases hz with rfl|h0
      · rcases (ed e).2 with ⟨_,he,_⟩|⟨_,he,h0,_⟩
        · omega
        · exact fun k hk => (h0 k (by omega)).2
      · exact h0
    · exact ⟨[],j::(u++v),x,rfl,(nil ..).mpr ⟨le_rfl,rfl⟩,
        (cons ..).mpr ⟨le_rfl,a,e,floor_le nil cons (le_of_not_gt h)
          (cat nil cons s t)⟩,Or.inl rfl⟩

private lemma down {E : ℕ → (ℕ × (ℕ → ℕ)) → (ℕ × (ℕ → ℕ)) → Prop}
    {W : ℕ → List ℕ → (ℕ × (ℕ → ℕ)) → (ℕ × (ℕ → ℕ)) → Prop}
    (nil : ∀ m x y, W m [] x y ↔ m ≤ x.1 ∧ x = y)
    (cons : ∀ m j l x y, W m (j::l) x y ↔ m ≤ x.1 ∧ ∃ z, E j x z ∧ W m l z y)
    (ed : ∀ {j x y}, E j x y → 2 ≤ j ∧
      ((j < x.1 ∧ y.1 = x.1 ∧ x.2 j = 1 ∧ x.2 (j-1) = 0 ∧
        ∀ k, y.2 k = if k = j then 0 else if k = j+1 ∨ k+2 = j then
          (x.2 k + 1) % 3 else x.2 k) ∨
       ((x.1 = j ∨ x.1 = j+2) ∧ y.1 = j+1 ∧
        (∀ k, j ≤ k+1 → x.2 k = 0 ∧ y.2 k = 0) ∧
        ∀ k, y.2 k = if k+2 = j then (x.2 k + 1) % 3 else x.2 k)))
    {m l x y} (p : W m l x y) (h : m < x.1) (b : y.1 = m) :
    ∃ u v z, ∃ a : ℕ × (ℕ → ℕ), l = u ++ ((m-1)::v) ∧ W (m+1) u x z ∧ z.1 = m+1 ∧
      (∀ k, m ≤ k+2 → z.2 k = 0) ∧ a.1 = m ∧
      (∀ k, m ≤ k+2 → a.2 k = 0) ∧ W m v a y := by
  induction l generalizing x with
  | nil =>
    obtain ⟨_,rfl⟩ := (nil ..).mp p
    omega
  | cons j l ih =>
    obtain ⟨_,t,e,q⟩ := (cons ..).mp p
    by_cases ht : m < t.1
    · obtain ⟨u,v,z,a,rfl,r,s,yz,aa,ya,w⟩ := ih q ht
      exact ⟨j::u,v,z,a,rfl,(cons ..).mpr ⟨h,t,e,r⟩,s,yz,aa,ya,w⟩
    · have ht' := (walk_bounds nil cons q).1
      rcases (ed e).2 with ⟨_,he,_⟩|⟨hc,he,h0,_⟩
      · omega
      · have hj : j = m-1 := by omega
        exact ⟨[],l,x,t,by simp [hj],(nil ..).mpr ⟨h,rfl⟩,by omega,
          fun k hk => (h0 k (by omega)).1,by omega,fun k hk => (h0 k (by omega)).2,q⟩

private lemma rise {E : ℕ → (ℕ × (ℕ → ℕ)) → (ℕ × (ℕ → ℕ)) → Prop}
    {W : ℕ → List ℕ → (ℕ × (ℕ → ℕ)) → (ℕ × (ℕ → ℕ)) → Prop}
    (nil : ∀ m x y, W m [] x y ↔ m ≤ x.1 ∧ x = y)
    (cons : ∀ m j l x y, W m (j::l) x y ↔ m ≤ x.1 ∧ ∃ z, E j x z ∧ W m l z y)
    (ed : ∀ {j x y}, E j x y → 2 ≤ j ∧
      ((j < x.1 ∧ y.1 = x.1 ∧ x.2 j = 1 ∧ x.2 (j-1) = 0 ∧
        ∀ k, y.2 k = if k = j then 0 else if k = j+1 ∨ k+2 = j then
          (x.2 k + 1) % 3 else x.2 k) ∨
       ((x.1 = j ∨ x.1 = j+2) ∧ y.1 = j+1 ∧
        (∀ k, j ≤ k+1 → x.2 k = 0 ∧ y.2 k = 0) ∧
        ∀ k, y.2 k = if k+2 = j then (x.2 k + 1) % 3 else x.2 k)))
    {m l x y} (p : W m l x y) (h : x.1 = m) (g : ∃ j ∈ l, m ≤ j) :
    ∃ u v z, ∃ a : ℕ × (ℕ → ℕ), l = u ++ (m::v) ∧ W m u x z ∧ (∀ j ∈ u, j < m) ∧
      (∀ k, m ≤ k+1 → z.2 k = 0) ∧ a.1 = m+1 ∧
      (∀ k, m ≤ k+1 → a.2 k = 0) ∧ W m v a y := by
  induction l generalizing x with
  | nil => simp at g
  | cons j l ih =>
    obtain ⟨_,t,e,q⟩ := (cons ..).mp p
    have ht := (walk_bounds nil cons q).1
    rcases (ed e).2 with ⟨hj,he,_⟩|⟨hc,he,h0,_⟩
    · obtain ⟨i,hi,hi'⟩ := g
      obtain ⟨u,v,z,a,rfl,r,s,yz,aa,ya,w⟩ := ih q (by omega)
        ⟨i,(List.mem_cons.mp hi).resolve_left (by omega),hi'⟩
      exact ⟨j::u,v,z,a,rfl,(cons ..).mpr ⟨h.ge,t,e,r⟩,
        by intro i hi; rcases List.mem_cons.mp hi with rfl|hi; omega; exact s _ hi,yz,aa,ya,w⟩
    · have hj : j = m := by omega
      exact ⟨[],l,x,t,by simp [hj],(nil ..).mpr ⟨h.ge,rfl⟩,by simp,
        fun k hk => (h0 k (by omega)).1,by omega,fun k hk => (h0 k (by omega)).2,q⟩

private lemma cut_cat {C : ℕ → List ℕ → List ℕ}
    (zero : ∀ i, C i [] = [])
    (next : ∀ i j l, C i (j::l) =
      (if i ≤ j+1 ∧ j+1 ≤ i+2 then [j+1-i] else []) ++ C i l)
    (i : ℕ) (u v : List ℕ) : C i (u++v) = C i u ++ C i v := by
  induction u with
  | nil => simp [zero]
  | cons j u ih => simp only [List.cons_append,next,ih,List.append_assoc]


-- A floor two above the cut keeps the prefix moves out of its two
-- tested positions. The other allowed case is an ordinary interval.
set_option maxHeartbeats 800000 in
private lemma flow {E : ℕ → (ℕ × (ℕ → ℕ)) → (ℕ × (ℕ → ℕ)) → Prop}
    {W : ℕ → List ℕ → (ℕ × (ℕ → ℕ)) → (ℕ × (ℕ → ℕ)) → Prop}
    (nil : ∀ m x y, W m [] x y ↔ m ≤ x.1 ∧ x = y)
    (cons : ∀ m j l x y, W m (j::l) x y ↔ m ≤ x.1 ∧ ∃ z, E j x z ∧ W m l z y)
    (ed : ∀ {j x y}, E j x y → 2 ≤ j ∧
      ((j < x.1 ∧ y.1 = x.1 ∧ x.2 j = 1 ∧ x.2 (j-1) = 0 ∧
        ∀ k, y.2 k = if k = j then 0 else if k = j+1 ∨ k+2 = j then
          (x.2 k + 1) % 3 else x.2 k) ∨
       ((x.1 = j ∨ x.1 = j+2) ∧ y.1 = j+1 ∧
        (∀ k, j ≤ k+1 → x.2 k = 0 ∧ y.2 k = 0) ∧
        ∀ k, y.2 k = if k+2 = j then (x.2 k + 1) % 3 else x.2 k)))
    {C : ℕ → List ℕ → List ℕ}
    (zero : ∀ i, C i [] = [])
    (next : ∀ i j l, C i (j::l) =
      (if i ≤ j+1 ∧ j+1 ≤ i+2 then [j+1-i] else []) ++ C i l)
    {m k l x y} (p : W m l x y)
    (safe : k+2 ≤ m ∨ (x.1 = m ∧ ∀ j ∈ l, j < m))
    {R : ℕ → List ℕ → List ℕ → Prop}
    (add : ∀ i u v, R i u v → R ((i+1)%3) (u++[2]) v ∧ R ((i+1)%3) u (v++[0]))
    (take : ∀ u v, R 1 u v → R 0 (u++[0]) (v++[1]))
    (skip : ∀ u v, R 0 u v → R 0 (u++[1]) (v++[2]))
    {u v} (h : R (x.2 k) u v) :
    R (y.2 k) (u++C (k+1) l) (v++C k l) := by
  induction l generalizing x u v with
  | nil =>
    obtain ⟨_,rfl⟩ := (nil ..).mp p
    simpa [zero] using h
  | cons j l ih =>
    obtain ⟨hx,z,e,t⟩ := (cons ..).mp p
    have hz := (walk_bounds nil cons t).1
    have sf : k+2 ≤ m ∨ (x.1 = m ∧ j < m ∧ ∀ i ∈ l, i < m) := by
      simpa only [List.forall_mem_cons] using safe
    have st : k+2 ≤ m ∨ (z.1 = m ∧ ∀ i ∈ l, i < m) := by
      rcases sf with he|⟨a,b,c⟩
      · exact Or.inl he
      · right
        refine ⟨?_,c⟩
        rcases (ed e).2 with ⟨_,he,_⟩|⟨hc,he,_⟩ <;> omega
    rw [next, next k, ← List.append_assoc, ← List.append_assoc]
    apply ih t st
    obtain ⟨hj,hj'⟩ := ed e
    by_cases h0 : j = k
    · subst j
      simp only [show k+1 ≤ k+1 ∧ k+1 ≤ k+1+2 by omega, show k ≤ k+1 ∧ k+1 ≤ k+2 by omega,
         Nat.sub_self, Nat.add_sub_cancel_left]
      rcases hj' with ⟨_,_,h1,_,he⟩|⟨a,b,_⟩
      · rw [h1] at h
        rw [he, if_pos rfl]
        exact take u v h
      · omega
    by_cases h1 : j = k+1
    · subst j
      simp only [show k+1 ≤ k+1+1 ∧ k+1+1 ≤ k+1+2 by omega,
        show k ≤ k+1+1 ∧ k+1+1 ≤ k+2 by omega, 
        show k+1+1-(k+1) = 1 by omega, show k+1+1-k = 2 by omega]
      have hs : x.2 k = 0 ∧ z.2 k = 0 := by
        rcases hj' with ⟨_,_,_,h2,he⟩|⟨_,_,hc,_⟩
        · simp only [Nat.add_sub_cancel] at h2
          rw [he,if_neg (by omega),if_neg (by omega)]
          exact ⟨h2,h2⟩
        · exact hc k (by omega)
      rw [hs.1] at h
      rw [hs.2]
      exact skip u v h
    by_cases h2 : j = k+2
    · have he : z.2 k = (x.2 k + 1) % 3 := by
        rcases hj' with ⟨_,_,_,_,he⟩|⟨_,_,_,he⟩ <;> rw [he] <;> split_ifs <;> omega
      rw [if_pos (by omega),if_neg (by omega),List.append_nil,he,
        show j+1-(k+1) = 2 by omega]
      exact (add _ _ _ h).1
    by_cases h3 : j+1 = k
    · rw [if_neg (by omega),if_pos (by omega),List.append_nil,
        show j+1-k = 0 by omega]
      rcases hj' with ⟨_,_,_,_,he⟩|⟨a,b,_⟩
      · rw [he, if_neg (by omega), if_pos (by omega)]
        exact (add _ _ _ h).2
      · omega
    rw [if_neg (by omega),if_neg (by omega),List.append_nil,List.append_nil]
    rcases hj' with ⟨_,_,_,_,he⟩|⟨_,_,_,he⟩ <;> rw [he] <;> split_ifs <;> first | exact h | omega

private lemma cut_empty {C : ℕ → List ℕ → List ℕ}
    (zero : ∀ i, C i [] = [])
    (next : ∀ i j l, C i (j::l) =
      (if i ≤ j+1 ∧ j+1 ≤ i+2 then [j+1-i] else []) ++ C i l)
    {m l} (h : ∀ j ∈ l, j < m) : C (m+1) l = [] := by
  induction l with
  | nil => exact zero _
  | cons i l ih =>
    have a := h i (by simp)
    rw [next, if_neg (by omega), List.nil_append]
    exact ih (fun j hj => h j (List.mem_cons_of_mem _ hj))

private lemma plain {C : ℕ → List ℕ → List ℕ}
    (zero : ∀ i, C i [] = [])
    (next : ∀ i j l, C i (j::l) =
      (if i ≤ j+1 ∧ j+1 ≤ i+2 then [j+1-i] else []) ++ C i l)
    {W : ℕ → List ℕ → (ℕ × (ℕ → ℕ)) → (ℕ × (ℕ → ℕ)) → Prop}
    {T : ℕ → List ℕ → List ℕ → Prop}
    (tr : ∀ m k l x y, W m l x y →
      (k+2 ≤ m ∨ (x.1 = m ∧ ∀ j ∈ l, j < m)) →
      ∀ d, x.2 k = d → y.2 k = d → T d (C (k+1) l) (C k l))
    {Q : List ℕ → Prop}
    (q0 : ∀ x y, T 0 [] x → T 0 x y → Q y)
    {m l x y} (hm : 3 ≤ m) (p : W m l x y) (hx : x.1 = m)
    (h : ∀ j ∈ l, j < m)
    (ax : ∀ k, m ≤ k+1 → x.2 k = 0) (ay : ∀ k, m ≤ k+1 → y.2 k = 0) :
    Q (C (m-1) l) := by
  have safe := And.intro hx h
  have t := tr m m l x y p (.inr safe) 0 (ax _ (by omega)) (ay _ (by omega))
  have s := tr m (m-1) l x y p (.inr safe) 0 (ax _ (by omega)) (ay _ (by omega))
  rw [cut_empty zero next h] at t
  rw [show m-1+1 = m by omega] at s
  exact q0 _ _ t s

set_option maxHeartbeats 850000 in
private lemma balanced {E : ℕ → (ℕ × (ℕ → ℕ)) → (ℕ × (ℕ → ℕ)) → Prop}
    {W : ℕ → List ℕ → (ℕ × (ℕ → ℕ)) → (ℕ × (ℕ → ℕ)) → Prop}
    (nil : ∀ m x y, W m [] x y ↔ m ≤ x.1 ∧ x = y)
    (cons : ∀ m j l x y, W m (j::l) x y ↔ m ≤ x.1 ∧ ∃ z, E j x z ∧ W m l z y)
    (ed : ∀ {j x y}, E j x y → 2 ≤ j ∧
      ((j < x.1 ∧ y.1 = x.1 ∧ x.2 j = 1 ∧ x.2 (j-1) = 0 ∧
        ∀ k, y.2 k = if k = j then 0 else if k = j+1 ∨ k+2 = j then
          (x.2 k + 1) % 3 else x.2 k) ∨
       ((x.1 = j ∨ x.1 = j+2) ∧ y.1 = j+1 ∧
        (∀ k, j ≤ k+1 → x.2 k = 0 ∧ y.2 k = 0) ∧
        ∀ k, y.2 k = if k+2 = j then (x.2 k + 1) % 3 else x.2 k)))
    {C : ℕ → List ℕ → List ℕ}
    (zero : ∀ i, C i [] = [])
    (next : ∀ i j l, C i (j::l) =
      (if i ≤ j+1 ∧ j+1 ≤ i+2 then [j+1-i] else []) ++ C i l)
    {T : ℕ → List ℕ → List ℕ → Prop}
    (tr : ∀ m k l x y, W m l x y →
      (k+2 ≤ m ∨ (x.1 = m ∧ ∀ j ∈ l, j < m)) →
      ∀ d, x.2 k = d → y.2 k = d → T d (C (k+1) l) (C k l))
    {Q : List ℕ → Prop}
    (q0 : ∀ x y, T 0 [] x → T 0 x y → Q y)
    (qc : ∀ x y, Q x → Q y → Q (x++y))
    (qp : ∀ x y, Q x → T 0 x y → Q (2 :: y ++ [1]))
    (n : ℕ) {m l x y} (hn : l.length ≤ n) (hm : 3 ≤ m)
    (p : W m l x y) (hx : x.1 = m) (hy : y.1 = m)
    (ax : ∀ k, m ≤ k+1 → x.2 k = 0) (ay : ∀ k, m ≤ k+1 → y.2 k = 0) :
    Q (C (m-1) l) := by
  induction n generalizing m l x y with
  | zero =>
    apply plain zero next tr q0 hm p hx _ ax ay
    have : l = [] := by simpa using hn
    simp [this]
  | succ n ih =>
    by_cases h : ∃ j ∈ l, m ≤ j
    · obtain ⟨u,v,z,a,rfl,pre,small,az,ha,aa,tail⟩ := rise nil cons ed p hx h
      obtain ⟨s,t,b,c,rfl,mid,hb,ab,hc,ac,fin⟩ := down nil cons ed tail (by omega) hy
      simp only [List.length_append,List.length_cons] at hn
      have hpre := plain zero next tr q0 hm pre hx small ax az
      have hmid : Q (C m s) := by
        have q := ih (m := m+1) (l := s) (by omega) (by omega) mid ha hb
          (fun k h => aa k (by omega)) (fun k h => ab k (by omega))
        simpa using q
      have hfin := ih (m := m) (l := t) (by omega) hm fin hc hy
        (fun k h => ac k (by omega)) ay
      have trm := tr (m+1) (m-1) s a b mid (.inl (by omega)) 0
        (aa _ (by omega)) (ab _ (by omega))
      rw [show m-1+1 = m by omega] at trm
      have pair := qp _ _ hmid trm
      rw [cut_cat zero next, next, if_pos (by omega), show m+1-(m-1)=2 by omega,
        cut_cat zero next, next, if_pos (by omega), show m-1+1-(m-1)=1 by omega]
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using
        qc _ _ hpre (qc _ _ pair hfin)
    · exact plain zero next tr q0 hm p hx
        (fun j hj => Nat.lt_of_not_ge (fun he => h ⟨j,hj,he⟩)) ax ay

private lemma positive {E : ℕ → (ℕ × (ℕ → ℕ)) → (ℕ × (ℕ → ℕ)) → Prop}
    {W : ℕ → List ℕ → (ℕ × (ℕ → ℕ)) → (ℕ × (ℕ → ℕ)) → Prop}
    (nil : ∀ m x y, W m [] x y ↔ m ≤ x.1 ∧ x = y)
    (cons : ∀ m j l x y, W m (j::l) x y ↔ m ≤ x.1 ∧ ∃ z, E j x z ∧ W m l z y)
    (ed : ∀ {j x y}, E j x y → 2 ≤ j ∧
      ((j < x.1 ∧ y.1 = x.1 ∧ x.2 j = 1 ∧ x.2 (j-1) = 0 ∧
        ∀ k, y.2 k = if k = j then 0 else if k = j+1 ∨ k+2 = j then
          (x.2 k + 1) % 3 else x.2 k) ∨
       ((x.1 = j ∨ x.1 = j+2) ∧ y.1 = j+1 ∧
        (∀ k, j ≤ k+1 → x.2 k = 0 ∧ y.2 k = 0) ∧
        ∀ k, y.2 k = if k+2 = j then (x.2 k + 1) % 3 else x.2 k)))
    {m l x y} (p : W m l x y) (h : 3 ≤ x.1) : 3 ≤ y.1 := by
  induction l generalizing x with
  | nil =>
    obtain ⟨_,rfl⟩ := (nil ..).mp p
    exact h
  | cons j l ih =>
    obtain ⟨_,t,e,q⟩ := (cons ..).mp p
    apply ih q
    obtain ⟨hj,he⟩ := ed e
    rcases he with ⟨_,he,_⟩|⟨_,he,_⟩ <;> omega

private lemma small_cut {E : ℕ → (ℕ × (ℕ → ℕ)) → (ℕ × (ℕ → ℕ)) → Prop}
    {W : ℕ → List ℕ → (ℕ × (ℕ → ℕ)) → (ℕ × (ℕ → ℕ)) → Prop}
    (_nil : ∀ m x y, W m [] x y ↔ m ≤ x.1 ∧ x = y)
    (cons : ∀ m j l x y, W m (j::l) x y ↔ m ≤ x.1 ∧ ∃ z, E j x z ∧ W m l z y)
    (ed : ∀ {j x y}, E j x y → 2 ≤ j ∧
      ((j < x.1 ∧ y.1 = x.1 ∧ x.2 j = 1 ∧ x.2 (j-1) = 0 ∧
        ∀ k, y.2 k = if k = j then 0 else if k = j+1 ∨ k+2 = j then
          (x.2 k + 1) % 3 else x.2 k) ∨
       ((x.1 = j ∨ x.1 = j+2) ∧ y.1 = j+1 ∧
        (∀ k, j ≤ k+1 → x.2 k = 0 ∧ y.2 k = 0) ∧
        ∀ k, y.2 k = if k+2 = j then (x.2 k + 1) % 3 else x.2 k)))
    {C : ℕ → List ℕ → List ℕ}
    (zero : ∀ i, C i [] = [])
    (next : ∀ i j l, C i (j::l) =
      (if i ≤ j+1 ∧ j+1 ≤ i+2 then [j+1-i] else []) ++ C i l)
    {m l x y} (p : W m l x y) : C 0 l = [] := by
  induction l generalizing x with
  | nil => exact zero _
  | cons j l ih =>
    obtain ⟨_,t,e,q⟩ := (cons ..).mp p
    have hj := (ed e).1
    rw [next, if_neg (by omega), ih q, List.nil_append]

private lemma contains_rise {E : ℕ → (ℕ × (ℕ → ℕ)) → (ℕ × (ℕ → ℕ)) → Prop}
    {W : ℕ → List ℕ → (ℕ × (ℕ → ℕ)) → (ℕ × (ℕ → ℕ)) → Prop}
    (nil : ∀ m x y, W m [] x y ↔ m ≤ x.1 ∧ x = y)
    (cons : ∀ m j l x y, W m (j::l) x y ↔ m ≤ x.1 ∧ ∃ z, E j x z ∧ W m l z y)
    (ed : ∀ {j x y}, E j x y → 2 ≤ j ∧
      ((j < x.1 ∧ y.1 = x.1 ∧ x.2 j = 1 ∧ x.2 (j-1) = 0 ∧
        ∀ k, y.2 k = if k = j then 0 else if k = j+1 ∨ k+2 = j then
          (x.2 k + 1) % 3 else x.2 k) ∨
       ((x.1 = j ∨ x.1 = j+2) ∧ y.1 = j+1 ∧
        (∀ k, j ≤ k+1 → x.2 k = 0 ∧ y.2 k = 0) ∧
        ∀ k, y.2 k = if k+2 = j then (x.2 k + 1) % 3 else x.2 k)))
    {m l x y} (p : W m l x y) (h : x.1 = m) (b : m < y.1) : m ∈ l := by
  induction l generalizing x with
  | nil =>
    obtain ⟨_,rfl⟩ := (nil ..).mp p
    omega
  | cons j l ih =>
    obtain ⟨_,t,e,q⟩ := (cons ..).mp p
    have ht := (walk_bounds nil cons q).1
    rcases (ed e).2 with ⟨_,he,_⟩|⟨hc,he,_⟩
    · exact List.mem_cons_of_mem _ (ih q (by omega))
    · exact List.mem_cons.mpr (Or.inl (by omega))

private lemma cut_mark {C : ℕ → List ℕ → List ℕ}
    (_zero : ∀ i, C i [] = [])
    (next : ∀ i j l, C i (j::l) =
      (if i ≤ j+1 ∧ j+1 ≤ i+2 then [j+1-i] else []) ++ C i l)
    {l : List ℕ} {m : ℕ} (h : m ∈ l) (hm : 3 ≤ m) : 2 ∈ C (m-1) l := by
  induction l with
  | nil => simp at h
  | cons i l ih =>
    rw [next, List.mem_append]
    rcases List.mem_cons.mp h with rfl|h
    · left
      rw [if_pos (by omega)]
      exact List.mem_singleton.mpr (by omega)
    · exact Or.inr (ih h)

private lemma norm_end {E : ℕ → (ℕ × (ℕ → ℕ)) → (ℕ × (ℕ → ℕ)) → Prop}
    {W : ℕ → List ℕ → (ℕ × (ℕ → ℕ)) → (ℕ × (ℕ → ℕ)) → Prop}
    (nil : ∀ m x y, W m [] x y ↔ m ≤ x.1 ∧ x = y)
    (cons : ∀ m j l x y, W m (j::l) x y ↔ m ≤ x.1 ∧ ∃ z, E j x z ∧ W m l z y)
    (ed : ∀ {j x y}, E j x y → 2 ≤ j ∧
      ((j < x.1 ∧ y.1 = x.1 ∧ x.2 j = 1 ∧ x.2 (j-1) = 0 ∧
        ∀ k, y.2 k = if k = j then 0 else if k = j+1 ∨ k+2 = j then
          (x.2 k + 1) % 3 else x.2 k) ∨
       ((x.1 = j ∨ x.1 = j+2) ∧ y.1 = j+1 ∧
        (∀ k, j ≤ k+1 → x.2 k = 0 ∧ y.2 k = 0) ∧
        ∀ k, y.2 k = if k+2 = j then (x.2 k + 1) % 3 else x.2 k)))
    {m l x y} (p : W m l x y) (h : ∀ k, x.2 k < 3) : ∀ k, y.2 k < 3 := by
  induction l generalizing x with
  | nil =>
    obtain ⟨_,rfl⟩ := (nil ..).mp p
    exact h
  | cons j l ih =>
    obtain ⟨_,t,e,q⟩ := (cons ..).mp p
    apply ih q
    intro k
    have := h k
    rcases (ed e).2 with ⟨_,_,_,_,he⟩|⟨_,_,_,he⟩ <;> rw [he] <;> split_ifs <;> omega

set_option maxHeartbeats 650000 in
private lemma cyclic {E : ℕ → (ℕ × (ℕ → ℕ)) → (ℕ × (ℕ → ℕ)) → Prop}
    {W : ℕ → List ℕ → (ℕ × (ℕ → ℕ)) → (ℕ × (ℕ → ℕ)) → Prop}
    (nil : ∀ m x y, W m [] x y ↔ m ≤ x.1 ∧ x = y)
    (cons : ∀ m j l x y, W m (j::l) x y ↔ m ≤ x.1 ∧ ∃ z, E j x z ∧ W m l z y)
    (ed : ∀ {j x y}, E j x y → 2 ≤ j ∧
      ((j < x.1 ∧ y.1 = x.1 ∧ x.2 j = 1 ∧ x.2 (j-1) = 0 ∧
        ∀ k, y.2 k = if k = j then 0 else if k = j+1 ∨ k+2 = j then
          (x.2 k + 1) % 3 else x.2 k) ∨
       ((x.1 = j ∨ x.1 = j+2) ∧ y.1 = j+1 ∧
        (∀ k, j ≤ k+1 → x.2 k = 0 ∧ y.2 k = 0) ∧
        ∀ k, y.2 k = if k+2 = j then (x.2 k + 1) % 3 else x.2 k)))
    {C : ℕ → List ℕ → List ℕ}
    (zero : ∀ i, C i [] = [])
    (next : ∀ i j l, C i (j::l) =
      (if i ≤ j+1 ∧ j+1 ≤ i+2 then [j+1-i] else []) ++ C i l)
    {T : ℕ → List ℕ → List ℕ → Prop}
    (tr : ∀ m k l x y, W m l x y →
      (k+2 ≤ m ∨ (x.1 = m ∧ ∀ j ∈ l, j < m)) →
      ∀ d, x.2 k = d → y.2 k = d → T d (C (k+1) l) (C k l))
    {Q : List ℕ → Prop}
    (q0 : ∀ x y, T 0 [] x → T 0 x y → Q y)
    (qc : ∀ x y, Q x → Q y → Q (x++y))
    (qp : ∀ x y, Q x → T 0 x y → Q (2 :: y ++ [1]))
    {P : List ℕ → Prop} (p0 : P [])
    (up : ∀ d u v, d < 3 → T d u v → P v → P u)
    (no : ∀ w, 2 ∈ w → Q w → ¬ P w)
    {l x y j} (p : W 0 l x y) (last : E j y x)
    (bx : 3 ≤ x.1) (byx : x.1 < y.1)
    (norm : ∀ k, x.2 k < 3)
    (ax : ∀ k, x.1 ≤ k+2 → x.2 k = 0) : False := by
  obtain ⟨u,v,z,rfl,a,b,hz⟩ := lowest nil cons ed p
  have hm := positive nil cons ed a bx
  have az : ∀ k, z.1 ≤ k+1 → z.2 k = 0 := by
    rcases hz with rfl|hz
    · exact fun k h => ax k (by omega)
    · exact fun k h => hz k (by omega)
  have le := (walk_bounds nil cons a).1
  have marked := contains_rise nil cons ed b rfl (lt_of_le_of_lt le byx)
  have close : W z.1 (v++j::u) z z :=
    cat nil cons b ((cons ..).mpr ⟨by omega,x,last,a⟩)
  have top := balanced nil cons ed zero next tr q0 qc qp _ le_rfl hm close rfl rfl az az
  have lit := cut_mark zero next (List.mem_append_left (j::u) marked) hm
  apply no _ lit top
  have bound := norm_end nil cons ed a norm
  suffices below : ∀ k, k < z.1 → P (C k (v++j::u)) from below _ (by omega)
  intro k
  induction k with
  | zero =>
    intro _
    rw [small_cut nil cons ed zero next close]
    exact p0
  | succ k ih =>
    intro h
    exact up _ _ _ (bound k)
      (tr _ k _ _ _ close (.inl (by omega)) _ rfl rfl) (ih (by omega))

-- A literal rewrite can be read without carrying the run lengths.
set_option maxHeartbeats 900000 in
private lemma code :
    let E := fun (j : ℕ) (x y : (ℕ × (ℕ → ℕ))) => 2 ≤ j ∧
      ((j < x.1 ∧ y.1 = x.1 ∧ x.2 j = 1 ∧ x.2 (j-1) = 0 ∧
        ∀ k, y.2 k = if k = j then 0 else if k = j+1 ∨ k+2 = j then
          (x.2 k + 1) % 3 else x.2 k) ∨
       ((x.1 = j ∨ x.1 = j+2) ∧ y.1 = j+1 ∧
        (∀ k, j ≤ k+1 → x.2 k = 0 ∧ y.2 k = 0) ∧
        ∀ k, y.2 k = if k+2 = j then (x.2 k + 1) % 3 else x.2 k))
    ∃ g : Word → ℕ → ℕ,
      (∀ v k, g v k < 3) ∧
      (∀ v k, v.count 1 < k → g v k = 0) ∧
      (∀ x y : Word, Step x y →
        (x.count 1, g x) = (y.count 1, g y) ∨
        ∃ j, E j (x.count 1,g x) (y.count 1,g y)) ∧
      (∀ v x : Word, (x = 1::1::v ∨ x = 1::1::1::1::v) →
        E (v.count 1+2) (x.count 1,g x) (v.count 1+3,g (1::1::1::0::v))) ∧
      ∀ v k, v.count 1 < k → g (1::1::1::0::v) k = 0 := by
  let gap : Word → ℕ → ℕ := List.rec (motive := fun _ : Word => ℕ → ℕ)
    (fun _ => 0) (fun a w r k =>
      if a = 0 ∧ w.count 1 = k then (r k + 1) % 3 else r k)
  have empty (k : ℕ) : gap [] k = 0 := rfl
  have gc (a : Fin 2) (w : Word) (k : ℕ) :
      gap (a::w) k = if a = 0 ∧ w.count 1 = k then (gap w k + 1) % 3 else gap w k := rfl
  have gap_lt (v : Word) (k : ℕ) : gap v k < 3 := by
    induction v with
    | nil => simp [empty]
    | cons a w ih => rw [gc]; split <;> omega

  have gap_b (v : Word) (k : ℕ) : gap (1 :: v) k = gap v k := by
    simp [gc]

  have gap_a (v : Word) (k : ℕ) :
      gap (0 :: v) k = if v.count 1 = k then (gap v k + 1) % 3 else gap v k := by
    simp [gc]

  have gap_above (v : Word) (k : ℕ) (h : v.count 1 < k) : gap v k = 0 := by
    induction v with
    | nil => rfl
    | cons a t ih =>
      simp only [List.count_cons] at h
      rw [gc, if_neg (by omega), ih (by omega)]

  have gap_append (u v : Word) (k : ℕ) :
      gap (u ++ v) k =
      (gap v k + if v.count 1 ≤ k then gap u (k - v.count 1) else 0) % 3 := by
    induction u with
    | nil => simp [empty, Nat.mod_eq_of_lt (gap_lt v k)]
    | cons a u ih =>
      simp only [List.cons_append, gc, List.count_append, ih]
      split_ifs <;> omega

  have gap_del (u v : Word) (k : ℕ) :
      gap (u ++ [0,0,0] ++ v) k = gap (u ++ v) k := by
    rw [List.append_assoc, gap_append, gap_append u v]
    simp [gap_a]
    split <;> have := gap_lt v k <;> omega

  let fire (j : ℕ) (x y : Word) : Prop :=
      2 ≤ j ∧ j < x.count 1 ∧ y.count 1 = x.count 1 ∧
      gap x j = 1 ∧ gap x (j-1) = 0 ∧
      ∀ k, gap y k = if k = j then 0
        else if k = j+1 ∨ k+2 = j then (gap x k + 1) % 3 else gap x k

  have split_fire (u v : Word) :
      fire (v.count 1 + 2) (u ++ [1,0,1,1] ++ v) (u ++ [0,1,1,1,0] ++ v) := by
    have h1 := gap_above v (v.count 1 + 1) (by omega)
    have h2 := gap_above v (v.count 1 + 2) (by omega)
    rw [List.append_assoc, List.append_assoc]
    refine ⟨by omega, by simp; omega, by simp, ?_, ?_, ?_⟩
    · rw [gap_append]
      simp [gap_b, gap_a, h2, Nat.add_assoc]
    · rw [gap_append]
      simp [gap_b, gap_a, h1, Nat.add_assoc]
    intro k
    rw [gap_append u, gap_append u]
    simp [gap_b, gap_a, Nat.add_assoc]
    have hv := gap_lt v k
    by_cases h : k = v.count 1 + 2
    · subst k
      simp [h2]
    split_ifs <;> omega
  refine ⟨gap,gap_lt,gap_above,?_,?_,?_⟩
  · rintro x y ⟨u,v,l,r,h,rfl,rfl⟩
    simp [rules] at h
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · left
      rw [List.append_nil]
      exact Prod.ext (by simp) (funext (gap_del u v))
    · obtain ⟨a,b⟩ := split_fire u v
      exact Or.inr ⟨_,a,Or.inl b⟩
  · intro v x hx
    refine ⟨by omega,Or.inr ⟨?_,by rfl,?_,?_⟩⟩
    · rcases hx with rfl|rfl <;> simp
    · intro k h
      have hk : v.count 1 < k := by omega
      rcases hx with rfl|rfl <;> simp [gap_b,gap_a,gap_above v k hk,ne_of_lt hk]
    · intro k
      rcases hx with rfl|rfl <;> simp [gap_b,gap_a,eq_comm]
  · intro v k hk
    simp [gap_b,gap_a,gap_above v k hk,ne_of_lt hk]

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → OMA.R_srs_aaa_babb_R2_H1_R1.H1 := by
  intro one nested
  let E := fun (j : ℕ) (x y : (ℕ × (ℕ → ℕ))) => 2 ≤ j ∧
      ((j < x.1 ∧ y.1 = x.1 ∧ x.2 j = 1 ∧ x.2 (j-1) = 0 ∧
        ∀ k, y.2 k = if k = j then 0 else if k = j+1 ∨ k+2 = j then
          (x.2 k + 1) % 3 else x.2 k) ∨
       ((x.1 = j ∨ x.1 = j+2) ∧ y.1 = j+1 ∧
        (∀ k, j ≤ k+1 → x.2 k = 0 ∧ y.2 k = 0) ∧
        ∀ k, y.2 k = if k+2 = j then (x.2 k + 1) % 3 else x.2 k))
  have ed : ∀ {j x y}, E j x y → 2 ≤ j ∧
      ((j < x.1 ∧ y.1 = x.1 ∧ x.2 j = 1 ∧ x.2 (j-1) = 0 ∧
        ∀ k, y.2 k = if k = j then 0 else if k = j+1 ∨ k+2 = j then
          (x.2 k + 1) % 3 else x.2 k) ∨
       ((x.1 = j ∨ x.1 = j+2) ∧ y.1 = j+1 ∧
        (∀ k, j ≤ k+1 → x.2 k = 0 ∧ y.2 k = 0) ∧
        ∀ k, y.2 k = if k+2 = j then (x.2 k + 1) % 3 else x.2 k)) := fun h => h
  let W : ℕ → List ℕ → (ℕ × (ℕ → ℕ)) → (ℕ × (ℕ → ℕ)) → Prop :=
    fun m => List.rec (motive := fun _ : List ℕ => (ℕ × (ℕ → ℕ)) → (ℕ × (ℕ → ℕ)) → Prop)
      (fun x y => m ≤ x.1 ∧ x = y)
      (fun j _ t x y => m ≤ x.1 ∧ ∃ z, E j x z ∧ t z y)
  have nil : ∀ m x y, W m [] x y ↔ m ≤ x.1 ∧ x = y := fun _ _ _ => Iff.rfl
  have cons : ∀ m j l x y, W m (j::l) x y ↔ m ≤ x.1 ∧ ∃ z, E j x z ∧ W m l z y :=
    fun _ _ _ _ _ => Iff.rfl
  let C : ℕ → List ℕ → List ℕ := fun i =>
    List.foldr (fun j t => (if i ≤ j+1 ∧ j+1 ≤ i+2 then [j+1-i] else []) ++ t) []
  have zero : ∀ i, C i [] = [] := fun _ => rfl
  have next : ∀ i j l, C i (j::l) =
      (if i ≤ j+1 ∧ j+1 ≤ i+2 then [j+1-i] else []) ++ C i l := fun _ _ _ => rfl
  let T := fun (d : ℕ) (u v : List ℕ) =>
    ∀ R : ℕ → List ℕ → List ℕ → Prop, R d [] [] →
      (∀ i x y, R i x y → R ((i+1)%3) (x++[2]) y ∧ R ((i+1)%3) x (y++[0])) →
      (∀ x y, R 1 x y → R 0 (x++[0]) (y++[1])) →
      (∀ x y, R 0 x y → R 0 (x++[1]) (y++[2])) → R d u v
  have tr : ∀ m k l x y, W m l x y →
      (k+2 ≤ m ∨ (x.1 = m ∧ ∀ j ∈ l, j < m)) →
      ∀ d, x.2 k = d → y.2 k = d → T d (C (k+1) l) (C k l) := by
    intro m k l x y p safe d hx hy R base add take skip
    rw [← hx] at base
    have r := flow nil cons ed zero next p safe (R := R) add take skip base
    simpa only [hy,List.nil_append] using r
  obtain ⟨P,Q,p0,up,q0,qc,qp,no⟩ := separate one nested
  obtain ⟨g,norm,_,ordinary,special,top⟩ := code
  let enc : Word → (ℕ × (ℕ → ℕ)) := fun x => (x.count 1,g x)
  let R : Word → Word → Prop := fun x y => Step x y ∨
    ∃ v : Word, (x = 1::1::v ∨ x = 1::1::1::1::v) ∧ y = 1::1::1::0::v
  have walk {x y : Word} (p : ReflTransGen R x y) :
      ∃ l, W 0 l (enc x) (enc y) := by
    induction p with
    | refl => exact ⟨[],(nil ..).mpr ⟨Nat.zero_le _, rfl⟩⟩
    | @tail b c _ e ih =>
      obtain ⟨l,prev⟩ := ih
      have event : enc b = enc c ∨ ∃ j, E j (enc b) (enc c) := by
        rcases e with h|⟨v,h,rfl⟩
        · exact ordinary b c h
        · right
          refine ⟨v.count 1+2,?_⟩
          have hs := special v b h
          have cnt : (1::1::1::0::v).count 1 = v.count 1 + 3 := by simp
          unfold enc
          rw [cnt]
          exact hs
      rcases event with he|⟨j,he⟩
      · rw [he] at prev
        exact ⟨l,prev⟩
      · exact ⟨l++[j],cat nil cons prev ((cons 0 j [] (enc b) (enc c)).mpr
          ⟨Nat.zero_le _,enc c,he,(nil 0 (enc c) (enc c)).mpr ⟨Nat.zero_le _,rfl⟩⟩)⟩
  change ∀ v : Word, ¬ ReflTransGen R (1::1::1::0::v) (1::1::1::1::v)
  intro v h
  obtain ⟨l,p⟩ := walk h
  have last : E (v.count 1+2) (enc (1::1::1::1::v)) (enc (1::1::1::0::v)) := by
    have cnt : (1::1::1::0::v).count 1 = v.count 1 + 3 := by simp
    unfold enc
    rw [cnt]
    exact special v _ (Or.inr rfl)
  apply cyclic nil cons ed zero next tr q0 qc qp p0 up no p last
  · simp [enc]
  · simp [enc]
  · exact norm _
  · intro k hk
    simp [enc] at hk
    exact top v k (by omega)

end OMA.R_srs_aaa_babb_R2_H1_R1_H1_R1
