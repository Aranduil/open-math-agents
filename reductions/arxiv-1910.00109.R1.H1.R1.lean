import OMAReductions.R_arxiv_1910_00109_R1

namespace OMA.R_arxiv_1910_00109_R1_H1_R1
open OMA.S_arxiv_1910_00109
open OMA.R_arxiv_1910_00109_R1

/-- Arbitrarily large surplus on a translated interval of indices. -/
def H1 : Prop :=
  ∀ (U : Set LinearForm) (l r : ℕ → LinearForm), isUlam U → standardForm U l r →
    ∀ D : ℕ, ∃ b L : ℕ, ∃ F : Finset ℕ, L + D < 2 * F.card ∧
      ∀ i ∈ F, b ≤ i ∧ i < b+L ∧ ∀ m : ℤ, ∃ a ≥ m, (3*(i:ℤ)+1,a) ∈ U

/-- For a row with a descending tail, the diagonal and its sum with
block one admit an alternative split with one crossing and one occupied row. -/
def H2 : Prop :=
  ∀ (U : Set LinearForm) (l r : ℕ → LinearForm), isUlam U → standardForm U l r →
    (∀ p ∈ U, 0 < p.1 → p.1 % 3 ≠ 0) →
    ∀ d : ℤ, 2 ≤ d → (∀ m : ℤ, ∃ a ≤ m, (3*d+2,a) ∈ U) →
      ∀ k : ℤ, k=d+d ∨ k=1+d →
        ∃ i j : ℤ, 0 ≤ i ∧ i ≠ 1 ∧ i < j ∧ i+j=k ∧
          (∀ m : ℤ, ∃ a ≥ m, (3*i+1,a) ∈ U) ∧ (∃ b, (3*j+2,b) ∈ U)

variable {U : Set LinearForm} {l r : ℕ → LinearForm}
variable (h : isUlam U) (s : standardForm U l r)
variable (z : ∀ p ∈ U, 0 < p.1 → p.1 % 3 ≠ 0)

include h s in
lemma unique_sum {n b : ℤ} (hn : 1 < n)
    (w : LinearForm × LinearForm)
    (hw : w.1 ∈ U ∧ w.2 ∈ U ∧ precedes w.1 w.2 ∧ w.1 + w.2 = (n,b))
    (hu : ∀ i a j c : ℤ, (i,a) ∈ U → (j,c) ∈ U →
      (i < j ∨ i = j ∧ a < c) → i+j = n → a+c = b → ((i,a),(j,c)) = w) :
    (n,b) ∈ U := by
  apply of_unique h s _ hn
  refine ⟨w,hw,?_⟩
  rintro ⟨⟨i,a⟩,⟨j,c⟩⟩ ⟨f,g,lt,e⟩
  exact hu i a j c f g lt (congrArg Prod.fst e) (congrArg Prod.snd e)

include h in
lemma clash {n b i a j c k d u v : ℤ} (hn : 1 < n)
    (x : (i,a) ∈ U) (y : (j,c) ∈ U) (xy : i < j ∨ i = j ∧ a < c)
    (e : i+j=n) (f : a+c=b)
    (t : (k,d) ∈ U) (w : (u,v) ∈ U) (tw : k < u ∨ k = u ∧ d < v)
    (g : k+u=n) (o : d+v=b) (ne : i ≠ k ∨ a ≠ d) : (n,b) ∉ U := by
  intro mem
  obtain ⟨p,_,uniq⟩ := ((h.2.2 _ (.inl hn)).mp mem).1.2
  have a1 := uniq ((i,a),(j,c)) ⟨x,y,xy,Prod.ext e f⟩
  have a2 := uniq ((k,d),(u,v)) ⟨t,w,tw,Prod.ext g o⟩
  have := congrArg Prod.fst (a1.trans a2.symm)
  simp at this
  omega

include h in
lemma pos {i a : ℤ} (x : (i,a) ∈ U) : (i = 0 ∧ a = 1) ∨ 0 < i := by
  simpa using positive h _ x

include h s in
lemma push {n b : ℤ} (hn : 1 < n) (prev : (n,b-1) ∈ U)
    (none : ∀ i a j c : ℤ, (i,a) ∈ U → (j,c) ∈ U → 0 < i →
      (i < j ∨ i = j ∧ a < c) → i+j=n → a+c=b → False) : (n,b) ∈ U := by
  apply unique_sum h s hn ((0,1),(n,b-1))
  · exact ⟨unit_mem h,prev,.inl (by change (0:ℤ) < n; omega),Prod.ext (zero_add _) (by dsimp; omega)⟩
  intro i a j c x y lt e f
  rcases pos h x with w | p
  · simp only [Prod.mk.injEq]; omega
  exact (none i a j c x y p lt e f).elim

include h in
lemma pull {n b : ℤ} (hn : 1 < n) (mem : (n,b) ∈ U)
    (none : ∀ i a j c : ℤ, (i,a) ∈ U → (j,c) ∈ U → 0 < i →
      (i < j ∨ i = j ∧ a < c) → i+j=n → a+c=b → False) : (n,b-1) ∈ U := by
  obtain ⟨⟨⟨i,a⟩,⟨j,c⟩⟩,⟨x,y,lt,e⟩,_⟩ := ((h.2.2 _ (.inl hn)).mp mem).1.2
  change (i < j ∨ i = j ∧ a < c) at lt
  change (i,a) ∈ U at x
  change (j,c) ∈ U at y
  have e1 : i+j=n := congrArg Prod.fst e
  have e2 : a+c=b := congrArg Prod.snd e
  rcases pos h x with w | p
  · rwa [show (n,b-1) = (j,c) by simp; omega]
  exact (none i a j c x y p lt e1 e2).elim

include h s in
lemma cross {n : ℤ} (unb : ∀ m : ℤ, ∃ a ≥ m, (n,a) ∈ U) :
    ∃ M : ℤ, (∀ a ≥ M, (n,a) ∈ U) ∧ ∀ b ≤ -M, (n+1,b) ∈ U := by
  obtain ⟨v,hv,vn⟩ := cofinal_rows h s (n+1)
  rw [s.2.2] at hv
  obtain ⟨j,_,g⟩ := Set.mem_iUnion.mp hv
  have hi : ∃ i, n < (r i).1 := ⟨j,by simp [precedes] at g; omega⟩
  let i := Nat.find hi
  have big : n < (r i).1 := Nat.find_spec hi
  have le : (l i).1 ≤ n := by
    by_contra! gt
    obtain ⟨a,ha,u⟩ := unb (if i=0 then 0 else (r (i-1)).2+1)
    rw [s.2.2] at u
    obtain ⟨k,b,c⟩ := Set.mem_iUnion.mp u
    rcases lt_trichotomy k i with lt|eq|lt
    · have d : (r k).1 ≤ n := le_of_not_gt (Nat.find_min hi lt)
      rw [if_neg (by omega : i ≠ 0)] at ha
      rcases lt_or_eq_of_le (show k ≤ i-1 by omega) with e|e
      · have w := ordered s e
        have t := s.1 (i-1)
        have q : (r (i-1)).1 ≤ n := le_of_not_gt (Nat.find_min hi (show i-1 < i by omega))
        simp [precedes] at c w t
        omega
      · rw [e] at c d
        simp [precedes] at c
        omega
    · subst k; simp [precedes] at b; omega
    · have w := ordered s lt
      simp [precedes] at b w
      omega
  refine ⟨max (l i).2 (-(r i).2), ?_, ?_⟩ <;> intro a ha <;> rw [s.2.2] <;>
    refine Set.mem_iUnion.mpr ⟨i,?_⟩ <;> simp [closedInterval,precedes] <;> omega

include h s in
lemma low_fill {n B : ℤ} (hn : 1 < n)
    (unb : ∀ m : ℤ, ∃ a ≥ m, (n-1,a) ∈ U)
    (none : ∀ i a j c : ℤ, (i,a) ∈ U → (j,c) ∈ U → 0 < i →
      (i < j ∨ i = j ∧ a < c) → i+j=n → a+c ≤ B → False) :
    ∀ b ≤ B, (n,b) ∈ U := by
  obtain ⟨M,_,down⟩ := cross h s unb
  rw [sub_add_cancel] at down
  intro b hb
  by_cases le : b ≤ -M
  · exact down b le
  have lower : -M ≤ b := by omega
  clear le
  induction b, lower using Int.leInduction with
  | base => exact down _ le_rfl
  | succ b _ ih =>
    apply push h s hn
    · rw [add_sub_cancel_right]; exact ih (by omega)
    · intro i a j c x y ip lt e f
      exact none i a j c x y ip lt e (by omega)

include z in
lemma nz {i a : ℤ} (u : (i,a) ∈ U) (p : 0 < i) : i%3 ≠ 0 := z _ u p

include h s in
lemma first (a : ℤ) : (1,a) ∈ U ↔ 0 ≤ a := by
  constructor
  · intro u
    by_contra! neg
    have := (h.1 (1,a) (by simp [precedes]; omega)).mp u
    simp at this
    omega
  intro ha
  induction a,ha using Int.leInduction with
  | base => exact (h.1 _ (by simp [precedes])).mpr (.inr rfl)
  | succ a ha ih =>
    let q : LinearForm := (1,a+1)
    obtain ⟨v,hv,gt⟩ := cofinal_rows h s 1
    obtain ⟨p,⟨hp,lo,up⟩,_,_,bound⟩ :=
      h.2.1 q v (.inl gt) ⟨v,hv,by simp [q,closedInterval,precedes]; omega⟩
    have big : precedes (1,0) p := by simp [q,precedes] at lo ⊢; omega
    have minp := ((h.2.2 p big).mp hp).2 q
    have nq : ¬precedes q p := by
      apply minp
      constructor
      · intro w hw lt
        by_contra bad
        have := (bound (show w ∈ U ∩ closedInterval q v from
          ⟨hw,bad,by simp [precedes] at *; omega⟩)).1
        exact this lt
      · refine ⟨((0,1),(1,a)), ⟨unit_mem h,ih,.inl (by change (0:ℤ) < 1; decide),by ext <;> simp [q,add_comm]⟩, ?_⟩
        rintro ⟨⟨i,b⟩,⟨j,c⟩⟩ ⟨x,_,lt,e⟩
        have xi := pos h (show (i,b) ∈ U from x)
        simp [precedes,q] at lt e ⊢
        omega
    have eq : p = (1,a+1) := by simp [precedes,q] at lo nq; ext <;> omega
    exact eq ▸ hp

include h s in
lemma second (b : ℤ) : (2,b) ∈ U ↔ b ≤ 0 ∨ b = 2 := by
  have down : ∀ b ≤ (0:ℤ), (2,b) ∈ U := by
    apply low_fill h s (by decide)
    · intro m
      exact ⟨max m 0, le_max_left _ _, (first h s _).mpr (le_max_right _ _)⟩
    intro i a j c x y ip lt e f
    rw [show i = 1 by omega] at x
    rw [show j = 1 by omega] at y
    rw [first h s] at x y
    omega
  have A := fun a ha => (first h s a).mpr ha
  have miss : (2,1) ∉ U :=
    clash h (by decide) (unit_mem h) (down 0 le_rfl) (by decide) rfl rfl
      (A 0 le_rfl) (A 1 (by decide)) (by decide) rfl rfl (by decide)
  constructor
  · intro u
    by_contra! bad
    have bb : 3 ≤ b := by by_contra! w; exact miss ((show b = 1 by omega) ▸ u)
    exact clash h (by decide) (A 0 le_rfl) (A b (by omega)) (by omega) rfl (by omega)
      (A 1 (by decide)) (A (b-1) (by omega)) (by omega) rfl (by omega) (by decide) u
  rintro (lo|rfl)
  · exact down b lo
  apply unique_sum h s (by decide) ((1,0),(1,2))
  · exact ⟨A 0 le_rfl,A 2 (by decide),.inr ⟨rfl,by decide⟩,rfl⟩
  intro i a j c x y lt e f
  rcases pos h x with p | p
  · exact (miss (by rwa [show (2,1) = (j,c) by simp; omega])).elim
  rw [show i = 1 by omega] at x
  rw [show j = 1 by omega] at y
  rw [first h s] at x y
  simp; omega

include h s in
lemma no3 (b : ℤ) : (3,b) ∉ U := by
  let a := max b 0
  have ha : b ≤ a := le_max_left _ _
  have hb : 0 ≤ a := le_max_right _ _
  exact clash h (by decide) ((first h s a).mpr hb) ((second h s (b-a)).mpr (.inl (by omega)))
    (by omega) rfl (by omega) ((first h s (a+1)).mpr (by omega))
    ((second h s (b-(a+1))).mpr (.inl (by omega))) (by omega) rfl (by omega) (by omega)

include h s in
lemma fourth (b : ℤ) : (4,b) ∈ U ↔ b=0 ∨ 2 ≤ b := by
  have B := fun a ha => (second h s a).mpr ha
  have B2 := B 2 (Or.inr rfl)
  have neg (a : ℤ) (ha : a < 0) : (4,a) ∉ U :=
    clash h (by decide) (B a (.inl ha.le)) (B 0 (.inl le_rfl)) (by omega) rfl (by omega)
      (B (a-2) (.inl (by omega))) B2 (by omega) rfl (by omega) (by omega)
  have produce (a : ℤ) (ha : a = 0 ∨ a = 2) (miss : (4,a-1) ∉ U) : (4,a) ∈ U := by
    apply unique_sum h s (by decide) ((2,a-2),(2,2))
    · exact ⟨B _ (.inl (by omega)),B2,.inr ⟨rfl,by dsimp; omega⟩,Prod.ext rfl (by dsimp; omega)⟩
    intro i d j c x y lt e f
    rcases pos h x with p|p
    · exact (miss (by rwa [show (4,a-1) = (j,c) by simp; omega])).elim
    have nj : j ≠ 3 := by rintro rfl; exact no3 h s c y
    rw [show i = 2 by omega] at x
    rw [show j = 2 by omega] at y
    rw [second h s] at x y
    simp; omega
  have zero := produce 0 (.inl rfl) (neg _ (by decide))
  have one : (4,1) ∉ U :=
    clash h (by decide) (unit_mem h) zero (by decide) rfl rfl
      (B (-1) (.inl (by decide))) B2 (by decide) rfl rfl (by decide)
  constructor
  · intro mem
    by_contra! bad
    have := le_of_not_gt (fun g => neg b g mem)
    exact one ((show b = 1 by omega) ▸ mem)
  rintro (rfl | ge)
  · exact zero
  induction b, ge using Int.leInduction with
  | base => exact produce 2 (.inr rfl) one
  | succ b hb ih =>
    apply push h s (by decide) (by rwa [add_sub_cancel_right])
    intro i d j c x y p lt e f
    have nj : j ≠ 3 := by rintro rfl; exact no3 h s c y
    rw [show i = 2 by omega] at x
    rw [show j = 2 by omega] at y
    rw [second h s] at x y
    omega

include h s in
lemma fifth (b : ℤ) : (5,b) ∈ U ↔ b ≤ -1 ∨ b=1 := by
  have A := fun a ha => (first h s a).mpr ha
  have C := fun a ha => (fourth h s a).mpr ha
  have split (i a j c : ℤ) (x : (i,a) ∈ U) (y : (j,c) ∈ U) (p : 0 < i)
      (lt : i < j ∨ i = j ∧ a < c) (e : i+j=5) :
      i=1 ∧ j=4 ∧ 0 ≤ a ∧ (c=0 ∨ 2 ≤ c) := by
    have nj : j ≠ 3 := by rintro rfl; exact no3 h s c y
    have ei : i=1 := by omega
    have ej : j=4 := by omega
    rw [ei] at x
    rw [ej] at y
    exact ⟨ei,ej,(first h s a).mp x,(fourth h s c).mp y⟩
  have down : ∀ b ≤ (-1:ℤ), (5,b) ∈ U := by
    apply low_fill h s (by decide)
    · intro m
      exact ⟨max m 2,le_max_left _ _,C _ (.inr (le_max_right _ _))⟩
    intro i a j c x y p lt e f
    have := split i a j c x y p lt e
    omega
  have zero : (5,0) ∉ U :=
    clash h (by decide) (unit_mem h) (down (-1) le_rfl) (by decide) rfl rfl
      (A 0 le_rfl) (C 0 (.inl rfl)) (by decide) rfl rfl (by decide)
  constructor
  · intro mem
    by_contra! bad
    have bb : 2 ≤ b := by by_contra! w; exact zero ((show b = 0 by omega) ▸ mem)
    exact clash h (by decide) (A b (by omega)) (C 0 (.inl rfl)) (by omega) rfl (by omega)
      (A (b-2) (by omega)) (C 2 (.inr le_rfl)) (by omega) rfl (by omega) (by omega) mem
  rintro (lo|rfl)
  · exact down _ lo
  apply unique_sum h s (by decide) ((1,1),(4,0))
  · exact ⟨A 1 (by decide),C 0 (.inl rfl),.inl (by decide),rfl⟩
  intro i a j c x y lt e f
  rcases pos h x with p|p
  · exact (zero (by rwa [show (5,0) = (j,c) by simp; omega])).elim
  have := split i a j c x y p lt e
  simp; omega

include h s in
lemma no6 (b : ℤ) : (6,b) ∉ U := by
  let a := max (b+1) 0
  have ha : b+1 ≤ a := le_max_left _ _
  have hb : 0 ≤ a := le_max_right _ _
  exact clash h (by decide) ((first h s a).mpr hb) ((fifth h s (b-a)).mpr (.inl (by omega)))
    (by omega) rfl (by omega) ((first h s (a+1)).mpr (by omega))
    ((fifth h s (b-(a+1))).mpr (.inl (by omega))) (by omega) rfl (by omega) (by omega)

include h s in
lemma seventh (b : ℤ) : (7,b) ∈ U ↔ 3 ≤ b := by
  have B := fun a ha => (second h s a).mpr ha
  have D := fun a ha => (fifth h s a).mpr ha
  have miss (a : ℤ) (ha : a ≤ 1) : (7,a) ∉ U :=
    clash h (by decide) (B (a-1) (.inl (by omega))) (D 1 (.inr rfl)) (by omega) rfl (by omega)
      (B 2 (.inr rfl)) (D (a-2) (.inl (by omega))) (by omega) rfl (by omega) (by omega)
  have split (i a j c : ℤ) (x : (i,a) ∈ U) (y : (j,c) ∈ U) (p : 0 < i)
      (lt : i < j ∨ i = j ∧ a < c) (e : i+j=7) :
      i=2 ∧ j=5 ∧ (a ≤ 0 ∨ a=2) ∧ (c ≤ -1 ∨ c=1) := by
    have nj : j ≠ 6 := by rintro rfl; exact no6 h s c y
    have ni : i ≠ 3 := by rintro rfl; exact no3 h s a x
    have ei : i=2 := by omega
    have ej : j=5 := by omega
    rw [ei] at x
    rw [ej] at y
    exact ⟨ei,ej,(second h s a).mp x,(fifth h s c).mp y⟩
  have two : (7,2) ∉ U := by
    intro u
    apply miss 1 le_rfl
    apply pull h (by decide) (b:=2) u
    intro i a j c x y p lt e f
    have := split i a j c x y p lt e
    omega
  constructor
  · intro u
    by_contra! bad
    rcases lt_or_eq_of_le (show b ≤ 2 by omega) with g|rfl
    · exact miss b (by omega) u
    · exact two u
  intro ge
  induction b, ge using Int.leInduction with
  | base =>
    apply unique_sum h s (by decide) ((2,2),(5,1))
    · exact ⟨B 2 (.inr rfl), D 1 (.inr rfl),.inl (by decide),rfl⟩
    intro i a j c x y lt e f
    rcases pos h x with p | p
    · exact (two (by rwa [show (7,2) = (j,c) by simp; omega])).elim
    have := split i a j c x y p lt e
    simp; omega
  | succ b hb ih =>
    apply push h s (by decide) (by rwa [add_sub_cancel_right])
    intro i a j c x y p lt e f
    have := split i a j c x y p lt e
    omega

include h s in
lemma safe {n : ℤ} (hn : 2 ≤ n)
    (free : ∀ i a : ℤ, (i,a) ∈ U → 0 < i → i ≤ 3*n+1 → i%3 ≠ 0)
    (bound : ∀ k : ℤ, 2 ≤ k → k ≤ n → ∀ a : ℤ, (3*k+1,a) ∈ U → 2 ≤ a) :
    ∀ i a j c : ℤ, (i,a) ∈ U → (j,c) ∈ U → 0 < i →
      (i < j ∨ i = j ∧ a < c) → i+j=3*n+2 → a+c ≤ 1 → False := by
  intro i a j c x y p lt e f
  have ni := free i a x p (by omega)
  have nj := free j c y (by omega) (by omega)
  have aux (k b : ℤ) (u : (k,b) ∈ U) (pk : 0 < k) (ek : k%3=1) (le : k ≤ 3*n+1) :
      0 ≤ b ∧ (k = 1 ∨ (k = 4 ∧ b = 0) ∨ 2 ≤ b) := by
    by_cases lo : k=1
    · subst k; exact ⟨(first h s b).mp u,.inl rfl⟩
    by_cases mid : k=4
    · subst k
      have := (fourth h s b).mp u
      omega
    have := bound (k/3) (by omega) (by omega) b (by rwa [show 3*(k/3)+1=k by omega])
    omega
  have w := aux i a x p (by omega) (by omega)
  have v := aux j c y (by omega) (by omega) (by omega)
  omega

include h s in
lemma eighth : ∀ b ≤ (1:ℤ), (8,b) ∈ U := by
  apply low_fill h s (by decide)
  · intro m
    exact ⟨max m 3,le_max_left _ _,(seventh h s _).mpr (le_max_right _ _)⟩
  apply safe h s (n:=2) (by decide)
  · intro i a x ip le
    have g : i ≠ 3 := by rintro rfl; exact no3 h s a x
    have f : i ≠ 6 := by rintro rfl; exact no6 h s a x
    omega
  intro k hk ke a u
  have : k=2 := by omega
  subst k
  have := (seventh h s a).mp u
  omega

include h s in
/-- The first two shift witnesses need no incidence assumption. -/
lemma small_shift (d : ℤ) (hd : 1 ≤ d) (le : d ≤ 2) :
    (∀ a : ℤ, 3 ≤ a → (1,a) ∈ U ∧ (3*d+1,a) ∈ U) ∧ (3*d+2,1) ∈ U := by
  rcases (show d=1 ∨ d=2 by omega) with rfl|rfl
  · exact ⟨fun a ha => ⟨(first h s _).mpr (by omega),(fourth h s _).mpr (.inr (by omega))⟩,
      (fifth h s _).mpr (.inr rfl)⟩
  exact ⟨fun a ha => ⟨(first h s _).mpr (by omega),(seventh h s _).mpr ha⟩,eighth h s 1 le_rfl⟩

include h s z in
lemma small_ray {i a : ℤ} (hi : 2 ≤ i)
    (bd : ∀ k : ℤ, 2 ≤ k → k ≤ i → ∀ b : ℤ, (3*k+1,b) ∈ U → 2 ≤ b)
    (ha : a ≤ 1) (u : (3*i+2,a) ∈ U) :
    ∀ b ≤ (1:ℤ), (3*i+2,b) ∈ U := by
  have free := safe h s hi (fun _ _ v p _ => nz z v p) bd
  have top : (3*i+2,1) ∈ U := by
    suffices ∀ c : ℤ, a ≤ c → c ≤ 1 → (3*i+2,c) ∈ U from this 1 ha le_rfl
    intro c hc
    induction c, hc using Int.leInduction with
    | base => exact fun _ => u
    | succ c _ ih =>
      intro le
      apply push h s (by omega)
      · rw [add_sub_cancel_right]; exact ih (by omega)
      intro j x m y vx vy p lt e f
      exact free j x m y vx vy p lt e (by omega)
  suffices ∀ d : ℤ, 0 ≤ d → (3*i+2,1-d) ∈ U by
    intro b hb
    simpa using this (1-b) (by omega)
  intro d hd
  induction d, hd using Int.leInduction with
  | base => simpa using top
  | succ d hd ih =>
    rw [← sub_sub]
    apply pull h (by omega) ih
    intro j x m y vx vy p lt e f
    exact free j x m y vx vy p lt e (by omega)

include h s z in
lemma high_or_full {j : ℤ} (hj : 2 ≤ j)
    (bd : ∀ k : ℤ, 2 ≤ k → k ≤ j → ∀ a : ℤ, (3*k+1,a) ∈ U → 2 ≤ a)
    (occ : ∃ c, (3*j+2,c) ∈ U) :
    (∃ c ≥ (2:ℤ), (3*j+2,c) ∈ U) ∨ ∀ b ≤ (1:ℤ), (3*j+2,b) ∈ U := by
  obtain ⟨c,u⟩ := occ
  rcases le_or_gt 2 c with g|g
  · exact .inl ⟨c,g,u⟩
  exact .inr (small_ray h s z hj bd (by omega) u)

include h s z in
lemma mixed {i j : ℤ} (hi : 0 ≤ i) (lt : i < j) (hj : 2 ≤ j)
    (bd : ∀ k : ℤ, 2 ≤ k → k ≤ j → ∀ a : ℤ, (3*k+1,a) ∈ U → 2 ≤ a)
    (unb : ∀ m : ℤ, ∃ a ≥ m, (3*i+1,a) ∈ U)
    (occ : ∃ c, (3*j+2,c) ∈ U) (b : ℤ) (hb : b ≤ 1) :
    ∃ a c : ℤ, (3*i+2,a) ∈ U ∧ (3*j+2,c) ∈ U ∧ a+c=b := by
  have avail : (∀ a ≤ (-1:ℤ), (3*i+2,a) ∈ U) ∧ ((3*i+2,0) ∈ U ∨ (3*i+2,1) ∈ U) := by
    rcases eq_or_lt_of_le hi with rfl|ip
    · exact ⟨fun a ha => (second h s a).mpr (.inl (by omega)),
        .inl ((second h s _).mpr (.inl le_rfl))⟩
    by_cases e : i=1
    · subst i
      exact ⟨fun a ha => (fifth h s a).mpr (.inl ha),
        .inr ((fifth h s _).mpr (.inr rfl))⟩
    have fill : ∀ b ≤ (1:ℤ), (3*i+2,b) ∈ U := by
      apply low_fill h s (by omega)
      · rwa [show 3*i+2-1=3*i+1 by omega]
      exact safe h s (by omega) (fun _ _ u p _ => nz z u p) (fun k hk le => bd k hk (by omega))
    exact ⟨fun a ha => fill a (by omega),.inr (fill 1 le_rfl)⟩
  rcases high_or_full h s z hj bd occ with ⟨c,hc,u⟩|down
  · exact ⟨_,c,avail.1 (b-c) (by omega),u,by omega⟩
  rcases avail.2 with u|u
  · exact ⟨0,b,u,down b hb,by omega⟩
  exact ⟨1,b-1,u,down _ (by omega),by omega⟩

include h s z in
lemma two_low (alt : H2) {n b i j a c : ℤ} (hn : 4 ≤ n) (hb : b ≤ 1)
    (bd : ∀ k : ℤ, 2 ≤ k → k < n → ∀ v : ℤ, (3*k+1,v) ∈ U → 2 ≤ v)
    (u : (3*n+1,b) ∈ U) (ip : 0 ≤ i) (ij : i ≤ j) (sum : i+j+1=n)
    (lo : a ≤ 1) (x : (3*i+2,a) ∈ U) (lc : c ≤ 1) (y : (3*j+2,c) ∈ U) : False := by
  have jp : 2 ≤ j := by omega
  have down := small_ray h s z jp (fun k hk le => bd k hk (by omega)) lc y
  by_cases bad : i=1 ∨ i=j
  · obtain ⟨r,t,rp,ne,lt,e,tr,ot⟩ :=
      alt U l r h s z j jp (fun m => ⟨min m 1,min_le_left _ _,down _ (min_le_right _ _)⟩)
        (i+j) (by omega)
    obtain ⟨d,f,w,v,eq⟩ := mixed h s z rp lt (by omega)
      (fun k hk le => bd k hk (by omega)) tr ot b hb
    rcases bad with e1|e1
    · subst i
      exact clash h (by omega) ((fifth h s 1).mpr (.inr rfl)) (down (b-1) (by omega))
        (by omega) (by omega) (by omega) w v (by omega) (by omega) eq (by omega) u
    exact clash h (by omega) (down (b-1) (by omega)) (down 1 le_rfl)
      (by omega) (by omega) (by omega) w v (by omega) (by omega) eq (by omega) u
  by_cases zero : i=0
  · subst i
    exact clash h (by omega) ((second h s 0).mpr (.inl le_rfl)) (down b hb)
      (by omega) (by omega) (by omega) ((second h s 2).mpr (.inr rfl)) (down (b-2) (by omega))
      (by omega) (by omega) (by omega) (by omega) u
  have left := small_ray h s z (show 2 ≤ i by omega)
    (fun k hk le => bd k hk (by omega)) lo x
  exact clash h (by omega) (left 0 (by decide)) (down b hb)
    (by omega) (by omega) (by omega) (left 1 le_rfl) (down (b-1) (by omega))
    (by omega) (by omega) (by omega) (by omega) u

include h s z in
lemma translate (alt : H2) {n b i j a c t : ℤ} (hn : 4 ≤ n) (hb : b ≤ 1)
    (bd : ∀ k : ℤ, 2 ≤ k → k < n → ∀ v : ℤ, (3*k+1,v) ∈ U → 2 ≤ v)
    (u : (3*n+1,b) ∈ U) (ip : 0 < i) (ij : i ≤ j) (sum : i+j=3*n+1)
    (x : (i,a) ∈ U) (y : (j,c) ∈ U) (low : a+c ≤ 1) (ht : t ≤ 1) :
    i < j ∧ ∃ v w : ℤ, (i,v) ∈ U ∧ (j,w) ∈ U ∧ v+w=t ∧
      (a ≤ 1 ∧ v ≤ 1 ∧ c = w ∧ 2 ≤ c ∨ c ≤ 1 ∧ w ≤ 1 ∧ a = v ∧ 2 ≤ a) := by
  have iz := nz z x ip
  have jz := nz z y (by omega)
  have ei : 3*(i/3)+2 = i := by omega
  have ej : 3*(j/3)+2 = j := by omega
  have ray (k d : ℤ) (kp : 0 < k) (ke : 3*(k/3)+2 = k)
      (lt : k/3 < n) (mem : (k,d) ∈ U) (le : d ≤ 1) :
      ∀ f ≤ (-1:ℤ), (k,f) ∈ U := by
    intro f hf
    by_cases m : k=2
    · subst k; exact (second h s _).mpr (.inl (by omega))
    by_cases m' : k=5
    · subst k; exact (fifth h s _).mpr (.inl hf)
    have down := small_ray h s z (show 2 ≤ k/3 by omega)
      (fun v pv lv => bd v pv (by omega)) le (by rwa [ke])
    rw [ke] at down
    exact down f (by omega)
  have no (a' c' : ℤ) (x' : (i,a') ∈ U) (y' : (j,c') ∈ U)
      (la : a' ≤ 1) (lc : c' ≤ 1) : False :=
    two_low h s z alt hn hb bd u (show 0 ≤ i/3 by omega) (show i/3 ≤ j/3 by omega)
      (by omega) la (by rwa [ei]) lc (by rwa [ej])
  have lt : i < j := by
    by_contra! ge
    have eq : i=j := by omega
    by_cases lo : a ≤ 1
    · exact no a a x (eq ▸ x) lo lo
    exact no c c (eq.symm ▸ y) y (by omega) (by omega)
  refine ⟨lt,?_⟩
  by_cases small : a ≤ 1
  · have large : 2 ≤ c := by by_contra! le; exact no a c x y small (by omega)
    exact ⟨_,_,ray i a ip ei (by omega) x small (t-c) (by omega),y,by omega,by omega⟩
  exact ⟨_,_,x,ray j c (by omega) ej (by omega) y (by omega) (t-a) (by omega),by omega,by omega⟩

include h s z in
lemma first_in_row {n b : ℤ} (hn : 4 ≤ n) (u : (3*n+1,b) ∈ U) :
    ∃ a ≤ b, (3*n+1,a) ∈ U ∧ ∀ c < a, (3*n+1,c) ∉ U := by
  have left (c : ℤ) (v : (3*n+1,c) ∈ U) :
      ∃ k, (l k).1 = 3*n+1 ∧ (l k).2 ≤ c := by
    obtain ⟨k,e|e⟩ := facing h s z v (by dsimp; omega)
    · exact ⟨k,e.2⟩
    · simp at e
  obtain ⟨k,ek,_⟩ := left b u
  have ex : ∃ k, (l k).1=3*n+1 := ⟨k,ek⟩
  let i := Nat.find ex
  have hi : (l i).1=3*n+1 := Nat.find_spec ex
  have low (c : ℤ) (v : (3*n+1,c) ∈ U) : (l i).2 ≤ c := by
    obtain ⟨j,ej,le⟩ := left c v
    rcases eq_or_lt_of_le (show i ≤ j from Nat.find_min' ex ej) with rfl|lt
    · exact le
    have t := ordered s lt
    have w := s.1 i
    simp [precedes] at t w
    omega
  refine ⟨_,low b u,?_,fun c hc v => (low c v).not_gt hc⟩
  rw [← hi]
  exact (ends s i).1

include h s z in
lemma lift_unique (alt : H2) {n b : ℤ} (hn : 4 ≤ n) (hb : b ≤ 1)
    (bd : ∀ k : ℤ, 2 ≤ k → k < n → ∀ v : ℤ, (3*k+1,v) ∈ U → 2 ≤ v)
    (u : (3*n+1,b) ∈ U) : False := by
  obtain ⟨t,le,mem,miss⟩ := first_in_row h s z hn u
  have big : 1 < 3*n+1 := by omega
  obtain ⟨⟨⟨i,a⟩,⟨j,c⟩⟩,⟨x,y,ij,e⟩,uniq⟩ := ((h.2.2 _ (.inl big)).mp mem).1.2
  change (i,a) ∈ U at x
  change (j,c) ∈ U at y
  change (i < j ∨ i=j ∧ a<c) at ij
  have sum : i+j=3*n+1 := congrArg Prod.fst e
  have val : a+c=t := congrArg Prod.snd e
  have ip : 0 < i := by
    rcases pos h x with g|g
    · exact (miss c (by omega) (by rwa [show 3*n+1=j by omega])).elim
    exact g
  have move := @translate U l r h s z alt n b
  obtain ⟨lt,v,w,vx,wy,add,side⟩ :=
    move (i:=i) (j:=j) (a:=a) (c:=c) (t:=t-1) hn hb bd u ip (by omega) sum x y
      (by omega) (by omega)
  apply miss (t-1) (by omega)
  apply unique_sum h s big ((i,v),(j,w)) ⟨vx,wy,.inl lt,Prod.ext sum add⟩
  intro i' a' j' c' x' y' ij' sum' val'
  rcases pos h x' with g|g
  · exact (miss c' (by omega) (by rwa [show 3*n+1=j' by omega])).elim
  obtain ⟨lt',v',w',vx',wy',add',side'⟩ :=
    move (i:=i') (j:=j') (a:=a') (c:=c') (t:=t) hn hb bd u g (by omega) sum' x' y'
      (by omega) (by omega)
  have same := uniq ((i',v'),(j',w')) ⟨vx',wy',.inl lt',Prod.ext sum' add'⟩
  simp only [Prod.mk.injEq] at same ⊢
  omega

include h s z in
lemma lower_bound (pairs : H2) (n : ℤ) (hn : 2 ≤ n) :
    ∀ b : ℤ, (3*n+1,b) ∈ U → 2 ≤ b := by
  induction n using Int.strongRec (m:=2) with
  | lt n lt => omega
  | ge n _ ih =>
    intro b u
    by_contra! low
    by_cases two : n=2
    · subst n
      have := (seventh h s b).mp u
      omega
    by_cases three : n=3
    · subst n
      exact clash h (by decide) ((second h s 0).mpr (.inl le_rfl)) (eighth h s b (by omega))
        (by omega) (by decide) (by omega) ((second h s 2).mpr (.inr rfl))
        (eighth h s (b-2) (by omega)) (by omega) (by decide) (by omega) (by decide) u
    exact lift_unique h s z pairs (by omega) (by omega) (fun k p lt => ih k lt p) u

include h s in
lemma witness (sur : H1) (d : ℤ) (hd : 0 < d) :
    ∃ i : ℤ, 2 ≤ i ∧
      (∀ m : ℤ, ∃ a ≥ m, (3*i+1,a) ∈ U) ∧
      (∀ m : ℤ, ∃ a ≥ m, (3*(i+d)+1,a) ∈ U) := by
  obtain ⟨b,L,F,ex,good⟩ := sur U l r h s (d.toNat+4)
  let G := F.filter (fun i => 2 ≤ i)
  have card : F.card ≤ G.card+2 := by
    have sub : F ⊆ G ∪ Finset.range 2 := by
      intro i u
      by_cases lo : 2 ≤ i
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨u,lo⟩)
      exact Finset.mem_union_right _ (Finset.mem_range.mpr (by omega))
    have le := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
    simpa using le
  let J := G.image (fun i => i+d.toNat)
  have size : J.card = G.card :=
    Finset.card_image_of_injective _ (fun i j eq => Nat.add_right_cancel eq)
  have sub : G ∪ J ⊆ Finset.Ico b (b+L+d.toNat) := by
    intro i hi
    apply Finset.mem_Ico.mpr
    rcases Finset.mem_union.mp hi with v|v
    · obtain ⟨a,c,_⟩ := good i (Finset.mem_filter.mp v).1
      omega
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp v
    obtain ⟨a,c,_⟩ := good j (Finset.mem_filter.mp hj).1
    omega
  have le := Finset.card_le_card sub
  rw [Nat.card_Ico] at le
  have := Finset.card_union_add_card_inter G J
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < (G ∩ J).card by omega)
  obtain ⟨u,v⟩ := Finset.mem_inter.mp hi
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp v
  obtain ⟨hj,gj⟩ := Finset.mem_filter.mp hj
  refine ⟨j,by omega,(good j hj).2.2,?_⟩
  rw [← show ((j+d.toNat : ℕ) : ℤ) = j+d by omega]
  exact (good _ (Finset.mem_filter.mp u).1).2.2

include h s in
lemma no_zero (sur : H1) : ∀ p ∈ U, 0 < p.1 → p.1 % 3 ≠ 0 := by
  rintro ⟨n,b⟩ u hn bad
  change 0 < n at hn
  change n%3=0 at bad
  obtain ⟨i,hi,x,y⟩ := witness h s sur (n/3) (by omega)
  obtain ⟨M,f,_⟩ := cross h s y
  obtain ⟨a,ha,t⟩ := x (M+1-b)
  have v := f (a+b-1) (by omega)
  have w := f (a+b) (by omega)
  rcases lt_or_ge n (3*i+1) with g|g
  · exact clash h (by omega) (unit_mem h) v (by omega) (by omega) (by omega)
      u t (by omega) (by omega) (by omega) (by omega) w
  exact clash h (by omega) (unit_mem h) v (by omega) (by omega) (by omega)
    t u (by omega) (by omega) (by omega) (by omega) w

theorem main : H1 → H2 → OMA.R_arxiv_1910_00109_R1.H1 := by
  intro sur pairs U l r h s d hd
  have z := no_zero h s sur
  obtain ⟨i,hi,x,y⟩ := witness h s sur d hd
  obtain ⟨M,f,_⟩ := cross h s x
  obtain ⟨N,g,_⟩ := cross h s y
  refine ⟨i,max M N,by omega,fun a ha => ⟨f a (by omega),g a (by omega)⟩,?_⟩
  apply low_fill h s (B:=1) (by omega) _ _ _ le_rfl
  · rwa [show 3*(i+d)+2-1=3*(i+d)+1 by omega]
  exact safe h s (by omega) (fun _ _ u p _ => nz z u p) (fun k hk _ => lower_bound h s z pairs k hk)

end OMA.R_arxiv_1910_00109_R1_H1_R1
