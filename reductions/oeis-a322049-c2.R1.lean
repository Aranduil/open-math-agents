import OMAStatements.S_oeis_a322049_c2

-- Reduction oeis-a322049-c2.R1 of A322049.
-- Credit: @Valdemar1703
-- Prior contributors and sources for the adapted parts are listed below.

namespace OMA.R_oeis_a322049_c2_R1

open OMA.S_oeis_a322049_c2

/-!
The split uses two separate properties.
H1 asks only that one fixed column have bounded displacement from the
new tips. The choice of column is free.
H2 is a half-plane copying law with an extra cap. The extra part supplies
a fifth image for a subfamily. In three rounds the count grows by at least
65 while the spatial scale grows by 64. See the accompanying argument at
https://github.com/Valdemar1703/open-math-agents/tree/6a887914e269d4a647550ca0fe3d2e867f2f4762/research/oeis-a322049/Bent/

Sources and credit
* A322049, A322050, A319018, and @PythonProgrammer77, notes 3322955
  and 3323369 on the corrected question (five corners and the indices).
* @rantech-za, OMA PR 194167 (symmetries and counting), as reproduced
  by @egil10 in PR 334536. The basic board lemmas below are adapted
  from those Apache-2.0 files, including the parent, bounds and tip
  arguments. See also @a458312 PRs 342819 and 343100 on A322051.
* Moving-tip periodicity was suggested in note 2409660 on A322049
  and discussed in notes 2150871 and 2181006 on A322051.
* For the sector geometry see @egil10 PR 334536 and A319018 notes
  2921709 (@Cameron-Lyons) and 3202340, 3202564 (@vavo). Also see
  @ksepehr PR 287958 and @ddanila's A322048 audit on passable edges.
-/

/-- At one fixed delay, eventual localization near the eight tips.
    The dyadic reset conjecture would give this with delay and radius zero. -/
def H1 : Prop :=
  ∃ j D K : ℕ, ∀ k ≥ K, ∀ x y : ℤ, (x,y) ∈ gen (2^k+j) \ gen (2^k+j-1) →
    ∃ d ∈ knight, |x-(2:ℤ)^k*d.1| ≤ (D:ℤ) ∧ |y-(2:ℤ)^k*d.2| ≤ (D:ℤ)

/-- A half-plane with an extra cap copies to the new tip. -/
def H2 : Prop :=
  ∀ (m k j : ℕ), 3 ≤ m → 3*j+1 = 4*4^m → 4*4^m ≤ 2^k →
    ∀ x y : ℤ, (x,y) ∈ gen j \ gen (j-1) →
      (0 ≤ 2*x+y ∨ 3*(4:ℤ)^m ≤ x+2*y) →
      (2*(2:ℤ)^k+x, (2:ℤ)^k+y) ∈ gen (2^k+j) \ gen (2^k+j-1)

namespace Corner

lemma mem_nbrs (a c : ℤ × ℤ) : c ∈ nbrs a ↔ c - a ∈ knight := by
  simp only [nbrs, Finset.mem_image]
  constructor
  · rintro ⟨d, hd, rfl⟩; simpa using hd
  · intro h; exact ⟨c - a, h, by abel⟩

lemma mem_gen_succ (m : ℕ) (c : ℤ × ℤ) : c ∈ gen (m+1) ↔ c ∈ gen m ∨
    ((∃ a ∈ gen m, c ∈ nbrs a) ∧ c ∉ gen m ∧ ((nbrs c).filter (fun d => d ∈ gen m)).card = 1) := by
  simp [gen]

/-- invariance of gen under an additive involution preserving knight -/
lemma gen_inv (f : ℤ × ℤ → ℤ × ℤ) (hadd : ∀ a b, f (a + b) = f a + f b)
    (hinv : ∀ c, f (f c) = c) (keep : ∀ d ∈ knight, f d ∈ knight) :
    ∀ m c, f c ∈ gen m ↔ c ∈ gen m := by
  have hk (d) : f d ∈ knight ↔ d ∈ knight := ⟨fun h => hinv d ▸ keep (f d) h,keep d⟩
  have hsub : ∀ a b, f (a - b) = f a - f b := by
    intro a b
    have := hadd (a - b) b
    rw [sub_add_cancel] at this
    rw [this]; abel
  have hn : ∀ a c, f c ∈ nbrs (f a) ↔ c ∈ nbrs a := by
    intro a c; rw [mem_nbrs, mem_nbrs, ← hsub, hk]
  have hz : f 0 = 0 := by
    have := hadd 0 0; simp at this; exact this
  have hz' : f (0, 0) = (0, 0) := hz
  have hfil : ∀ (P : ℤ × ℤ → Prop) [DecidablePred P], (∀ x, P (f x) ↔ P x) → ∀ c,
      ((nbrs (f c)).filter P).card = ((nbrs c).filter P).card := by
    intro P _ hP c
    apply Finset.card_bij (fun x _ => f x)
    · intro x hx
      simp only [Finset.mem_filter] at hx ⊢
      have h1 := hx.1
      rw [← hinv x] at h1
      exact ⟨(hn c (f x)).1 h1, (hP x).2 hx.2⟩
    · intro a _ b _ h; rw [← hinv a, ← hinv b, h]
    · intro y hy
      simp only [Finset.mem_filter] at hy
      refine ⟨f y, ?_, hinv y⟩
      simp only [Finset.mem_filter]
      exact ⟨(hn c y).2 hy.1, (hP y).2 hy.2⟩
  intro m
  induction m with
  | zero =>
    intro c; simp only [gen, Finset.mem_singleton]
    constructor
    · intro h; rw [← hinv c, h, hz']
    · rintro rfl; exact hz'
  | succ m ih =>
    intro c
    rw [mem_gen_succ, mem_gen_succ, ih, hfil _ ih]
    have hex : (∃ a ∈ gen m, f c ∈ nbrs a) ↔ (∃ a ∈ gen m, c ∈ nbrs a) := by
      constructor
      · rintro ⟨a, ha, hc⟩
        rw [← hinv a] at hc ha
        exact ⟨f a, (ih _).1 ha, (hn _ c).1 hc⟩
      · rintro ⟨a, ha, hc⟩
        exact ⟨f a, (ih a).2 ha, (hn a c).2 hc⟩
    rw [hex]

lemma knight_mem (d : ℤ × ℤ) : d ∈ knight ↔ d = (1, 2) ∨ d = (2, 1) ∨ d = (-1, 2) ∨ d = (-2, 1) ∨
    d = (1, -2) ∨ d = (2, -1) ∨ d = (-1, -2) ∨ d = (-2, -1) := by
  simp [knight]

lemma gen_sw : ∀ m (x y : ℤ), (y, x) ∈ gen m ↔ (x, y) ∈ gen m := by
  intro m x y
  refine gen_inv (fun c => (c.2, c.1)) (by intro a b; rfl) (by intro c; rfl) ?_ m (x, y)
  intro d hd
  rcases (knight_mem d).mp hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

lemma gen_nx : ∀ m (x y : ℤ), (-x, y) ∈ gen m ↔ (x, y) ∈ gen m := by
  intro m x y
  refine gen_inv (fun c => (-c.1, c.2)) (by intro a b; simp; abel) (by intro c; simp) ?_ m (x, y)
  intro d hd
  rcases (knight_mem d).mp hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

lemma gen_ny : ∀ m (x y : ℤ), (x, -y) ∈ gen m ↔ (x, y) ∈ gen m := by
  intro m x y
  refine gen_inv (fun c => (c.1, -c.2)) (by intro a b; simp; abel) (by intro c; simp) ?_ m (x, y)
  intro d hd
  rcases (knight_mem d).mp hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

lemma halves {α : Type*} [DecidableEq α] (N : Finset α) (f : α → α) (hinv : ∀ c, f (f c) = c)
    (hN : ∀ c ∈ N, f c ∈ N) (P : α → Prop) [DecidablePred P]
    (hP : ∀ c ∈ N, (P (f c) ↔ ¬ P c)) : N.card = 2 * (N.filter P).card := by
  rw [← Finset.card_filter_add_card_filter_not (s := N) P, two_mul]
  congr 1
  symm
  apply Finset.card_bij (fun x _ => f x)
  · intro x hx
    simp only [Finset.mem_filter] at hx ⊢
    exact ⟨hN x hx.1, fun h => (hP x hx.1).1 h hx.2⟩
  · intro a _ b _ h; rw [← hinv a, ← hinv b, h]
  · intro y hy
    simp only [Finset.mem_filter] at hy
    refine ⟨f y, ?_, hinv y⟩
    simp only [Finset.mem_filter]
    exact ⟨hN y hy.1, (hP y hy.1).2 hy.2⟩

lemma mem_nbrs' (p c : ℤ × ℤ) : p ∈ nbrs c ↔
    (p.1 - c.1 = 1 ∧ p.2 - c.2 = 2) ∨ (p.1 - c.1 = 2 ∧ p.2 - c.2 = 1) ∨
    (p.1 - c.1 = -1 ∧ p.2 - c.2 = 2) ∨ (p.1 - c.1 = -2 ∧ p.2 - c.2 = 1) ∨
    (p.1 - c.1 = 1 ∧ p.2 - c.2 = -2) ∨ (p.1 - c.1 = 2 ∧ p.2 - c.2 = -1) ∨
    (p.1 - c.1 = -1 ∧ p.2 - c.2 = -2) ∨ (p.1 - c.1 = -2 ∧ p.2 - c.2 = -1) := by
  rw [mem_nbrs, knight_mem]
  obtain ⟨a, b⟩ := p; obtain ⟨x, y⟩ := c
  simp only [Prod.mk_sub_mk, Prod.mk.injEq]

lemma one_nbr {t : ℕ} {c : ℤ × ℤ} (h : c ∈ gen (t+1) \ gen t) :
    ((nbrs c).filter (fun d => d ∈ gen t)).card = 1 := by
  rw [Finset.mem_sdiff, mem_gen_succ] at h
  rcases h with ⟨h | h, h'⟩
  · exact absurd h h'
  · exact h.2.2

lemma off_lines {t : ℕ} {c : ℤ × ℤ} (h : c ∈ gen (t+1) \ gen t) :
    c.2 ≠ 0 ∧ c.1 ≠ 0 ∧ c.1 ≠ c.2 := by
  have h1 := one_nbr h
  obtain ⟨x, y⟩ := c
  refine ⟨?_, ?_, ?_⟩
  · intro hy; simp only at hy; subst hy
    have := halves ((nbrs (x, 0)).filter (fun d => d ∈ gen t))
      (fun p : ℤ × ℤ => (p.1, -p.2)) (by intro p; simp) ?_ (fun p => 0 < p.2) ?_
    · omega
    · rintro ⟨a, b⟩ hp
      simp only [Finset.mem_filter, mem_nbrs'] at hp ⊢
      obtain ⟨hp1, hp2⟩ := hp
      refine ⟨?_, (gen_ny t a b).2 hp2⟩
      clear h h1 hp2
      rcases hp1 with h|h|h|h|h|h|h|h <;> omega
    · rintro ⟨a, b⟩ hp
      simp only [Finset.mem_filter, mem_nbrs'] at hp
      obtain ⟨hp1, hp2⟩ := hp
      clear h h1 hp2
      simp only
      rcases hp1 with h|h|h|h|h|h|h|h <;> omega
  · intro hx; simp only at hx; subst hx
    have := halves ((nbrs (0, y)).filter (fun d => d ∈ gen t))
      (fun p : ℤ × ℤ => (-p.1, p.2)) (by intro p; simp) ?_ (fun p => 0 < p.1) ?_
    · omega
    · rintro ⟨a, b⟩ hp
      simp only [Finset.mem_filter, mem_nbrs'] at hp ⊢
      obtain ⟨hp1, hp2⟩ := hp
      refine ⟨?_, (gen_nx t a b).2 hp2⟩
      clear h h1 hp2
      rcases hp1 with h|h|h|h|h|h|h|h <;> omega
    · rintro ⟨a, b⟩ hp
      simp only [Finset.mem_filter, mem_nbrs'] at hp
      obtain ⟨hp1, hp2⟩ := hp
      clear h h1 hp2
      simp only
      rcases hp1 with h|h|h|h|h|h|h|h <;> omega
  · intro hxy; simp only at hxy; subst hxy
    have := halves ((nbrs (x, x)).filter (fun d => d ∈ gen t))
      (fun p : ℤ × ℤ => (p.2, p.1)) (by intro p; simp) ?_ (fun p => p.2 < p.1) ?_
    · omega
    · rintro ⟨a, b⟩ hp
      simp only [Finset.mem_filter, mem_nbrs'] at hp ⊢
      obtain ⟨hp1, hp2⟩ := hp
      refine ⟨?_, (gen_sw t a b).2 hp2⟩
      clear h h1 hp2
      rcases hp1 with h|h|h|h|h|h|h|h <;> omega
    · rintro ⟨a, b⟩ hp
      simp only [Finset.mem_filter, mem_nbrs'] at hp
      obtain ⟨hp1, hp2⟩ := hp
      clear h h1 hp2
      simp only
      rcases hp1 with h|h|h|h|h|h|h|h <;> omega

lemma sector_count (t : ℕ) : (gen (t+1) \ gen t).card =
    8 * ((gen (t+1) \ gen t).filter (fun c => 0 < c.2 ∧ c.2 < c.1)).card := by
  set N := gen (t+1) \ gen t with hNdef
  have memN : ∀ (f : ℤ × ℤ → ℤ × ℤ), (∀ m c, f c ∈ gen m ↔ c ∈ gen m) → ∀ c ∈ N, f c ∈ N := by
    intro f hf c hc
    simp only [hNdef, Finset.mem_sdiff] at hc ⊢
    exact ⟨(hf _ c).2 hc.1, fun h => hc.2 ((hf _ c).1 h)⟩
  have e1 := halves N (fun p => (p.1, -p.2)) (by intro p; simp)
    (memN _ (fun m c => gen_ny m c.1 c.2)) (fun p => 0 < p.2)
    (by intro p hp; have := off_lines hp; simp only; omega)
  have e2 := halves (N.filter (fun p => 0 < p.2)) (fun p => (-p.1, p.2)) (by intro p; simp)
    (by
      intro p hp; simp only [Finset.mem_filter] at hp ⊢
      exact ⟨memN _ (fun m c => gen_nx m c.1 c.2) p hp.1, hp.2⟩)
    (fun p => 0 < p.1)
    (by intro p hp; rw [Finset.mem_filter] at hp; have := off_lines hp.1; simp only; omega)
  have e3 := halves ((N.filter (fun p => 0 < p.2)).filter (fun p => 0 < p.1))
    (fun p => (p.2, p.1)) (by intro p; simp)
    (by
      intro p hp; simp only [Finset.mem_filter] at hp ⊢
      exact ⟨⟨memN _ (fun m c => gen_sw m c.1 c.2) p hp.1.1, hp.2⟩, hp.1.2⟩)
    (fun p => p.2 < p.1)
    (by intro p hp; simp only [Finset.mem_filter] at hp; have := off_lines hp.1.1; simp only; omega)
  have e4 : ((N.filter (fun p => 0 < p.2)).filter (fun p => 0 < p.1)).filter (fun p => p.2 < p.1)
      = N.filter (fun c => 0 < c.2 ∧ c.2 < c.1) := by
    ext p; simp only [Finset.mem_filter]; constructor
    · rintro ⟨⟨⟨h, a⟩, b⟩, c⟩; exact ⟨h, a, c⟩
    · rintro ⟨h, a, c⟩; exact ⟨⟨⟨h, a⟩, by omega⟩, c⟩
  rw [e1, e2, e3, e4]; ring

lemma gen_mono (m : ℕ) : gen m ⊆ gen (m+1) := by
  intro c hc
  simp only [gen]
  exact Finset.mem_union_left _ hc

lemma new_card (t : ℕ) :
    (gen (t+1) \ gen t).card = (gen (t+1)).card - (gen t).card :=
  Finset.card_sdiff_of_subset (gen_mono t)

lemma row_eq (n j : ℕ) :
    row n j = (gen (2^n + j) \ gen (2^n + j - 1)).card / 8 := by
  obtain ⟨t, ht⟩ : ∃ t, 2^n + j = t + 1 := ⟨2^n + j - 1, by have := Nat.one_le_two_pow (n := n); omega⟩
  have h1 : 2^n + 1 + j - 1 = t + 1 := by omega
  have h2 : 2^n + 1 + j - 2 = t := by omega
  have h3 : t + 1 - 1 = t := by omega
  rw [row, b, h1, h2, ht, h3, new_card]

lemma reverse_step {a c : ℤ × ℤ} (h : c ∈ nbrs a) : a ∈ nbrs c := by
  rw [mem_nbrs] at h ⊢
  rw [← neg_sub c a]
  rcases (knight_mem _).mp h with h | h | h | h | h | h | h | h <;> rw [h] <;> decide

lemma parent_new {t : ℕ} {c a : ℤ × ℤ}
    (hc : c ∈ gen (t+2) \ gen (t+1))
    (ha : a ∈ gen (t+1)) (hn : c ∈ nbrs a) :
    a ∈ gen (t+1) \ gen t := by
  refine Finset.mem_sdiff.mpr ⟨ha, ?_⟩
  intro old
  have hca : a ∈ nbrs c := reverse_step hn
  have hu := one_nbr hc
  have he : ((nbrs c).filter (fun d => d ∈ gen t)) =
      ((nbrs c).filter (fun d => d ∈ gen (t+1))) := by
    obtain ⟨b,hb⟩ := Finset.card_eq_one.mp hu
    have hab : a ∈ ({b} : Finset (ℤ × ℤ)) := by
      rw [← hb]
      exact Finset.mem_filter.mpr ⟨hca, ha⟩
    have e := Finset.mem_singleton.mp hab
    apply Finset.Subset.antisymm
    · intro x hx
      obtain ⟨hx1,hx2⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hx1, gen_mono t hx2⟩
    · rw [hb, ← e]
      exact Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨hca,old⟩)
  have hv := (Finset.mem_sdiff.mp hc).2
  apply hv
  rw [mem_gen_succ]
  exact Or.inr ⟨⟨a,old,hn⟩, fun h => hv (gen_mono t h), by rw [he]; exact hu⟩

lemma birth_iff (t : ℕ) (p : ℤ × ℤ) : p ∈ gen (t+1) ↔ p ∈ gen t ∨
    ((nbrs p).filter (fun c => c ∈ gen t)).card = 1 := by
  rw [mem_gen_succ]
  constructor
  · exact fun h => h.imp_right (fun k => k.2.2)
  · rintro (ho|hc)
    · exact Or.inl ho
    by_cases ho : p ∈ gen t
    · exact Or.inl ho
    refine Or.inr ⟨?_,ho,hc⟩
    obtain ⟨a,ha⟩ := Finset.card_eq_one.mp hc
    have hx : a ∈ (nbrs p).filter (fun c => c ∈ gen t) := by rw [ha]; simp
    obtain ⟨hp,hg⟩ := Finset.mem_filter.mp hx
    exact ⟨a,hg,reverse_step hp⟩

lemma sum_bound {t : ℕ} {p : ℤ × ℤ} (hp : p ∈ gen t) :
    p.1 + p.2 ≤ 3 * (t : ℤ) := by
  induction t generalizing p with
  | zero =>
    rw [gen, Finset.mem_singleton] at hp
    subst p
    decide
  | succ t ih =>
    rw [mem_gen_succ] at hp
    rcases hp with hp | ⟨⟨a,ha,hn⟩,_⟩
    · have := ih hp
      omega
    have := ih ha
    rw [mem_nbrs'] at hn
    rcases hn with h|h|h|h|h|h|h|h <;> omega

lemma x_bound {t : ℕ} {p : ℤ × ℤ} (hp : p ∈ gen t) :
    p.1 ≤ 2 * (t : ℤ) := by
  induction t generalizing p with
  | zero =>
    rw [gen, Finset.mem_singleton] at hp
    subst p
    decide
  | succ t ih =>
    rw [mem_gen_succ] at hp
    rcases hp with hp | ⟨⟨a,ha,hn⟩,_⟩
    · have := ih hp
      omega
    have := ih ha
    rw [mem_nbrs'] at hn
    rcases hn with h|h|h|h|h|h|h|h <;> omega

lemma tip_live (t : ℕ) : (2*(t:ℤ), (t:ℤ)) ∈ gen t := by
  induction t with
  | zero => simp [gen]
  | succ t ih =>
    apply (birth_iff _ _).mpr
    right
    apply Finset.card_eq_one.mpr
    refine ⟨(2*(t:ℤ), (t:ℤ)), ?_⟩
    ext p
    rw [Finset.mem_singleton, Finset.mem_filter]
    constructor
    · rintro ⟨hn, hp⟩
      have he := x_bound hp
      have hs := sum_bound hp
      rw [mem_nbrs'] at hn
      dsimp only at hn ⊢
      rcases hn with h|h|h|h|h|h|h|h <;> apply Prod.ext <;> omega
    · rintro rfl
      refine ⟨?_, ih⟩
      rw [mem_nbrs']
      dsimp only
      omega

lemma tip_born (t : ℕ) (ht : 0 < t) :
    (2*(t:ℤ),(t:ℤ)) ∈ gen t \ gen (t-1) := by
  refine Finset.mem_sdiff.mpr ⟨tip_live t, ?_⟩
  intro h
  have he := x_bound h
  dsimp only at he
  omega

/- A periodic finite input drives one bit. Equal bits p or 2p apart
   remain equal. Among three bits two coincide, which pays for the
   transient and at most doubles the input period. -/
lemma drive (F : ℕ → Prop) (p : ℕ)
    (step : ∀ a b : ℕ, p ≤ a+1 → (b = a+p ∨ b = a+p+p) →
      (F a ↔ F b) → (F (a+1) ↔ F (b+1))) (n : ℕ) (hn : 2*p ≤ n+1) :
    F n ↔ F (n+2*p) := by
  have move (a b : ℕ) (ha : p ≤ a+1) (hab : b = a+p ∨ b = a+p+p)
      (h : F a ↔ F b) (k : ℕ) : F (a+k) ↔ F (b+k) := by
    induction k with
    | zero => exact h
    | succ k ih => exact step (a+k) (b+k) (by omega) (by omega) ih
  have hp : p ≤ n := by omega
  by_cases h : F n ↔ F (n+p)
  · have h' := move _ _ (by omega) (Or.inl rfl) h p
    rw [show n+2*p = n+p+p by omega]
    exact h.trans h'
  by_cases e : F (n-p) ↔ F n
  · have he := move (n-p) n (by omega) (by omega) e p
    rw [Nat.sub_add_cancel hp] at he
    exact (h he).elim
  have g : F (n-p) ↔ F (n+p) := by tauto
  rw [show n+2*p = n+p+p by omega]
  simpa only [Nat.sub_add_cancel hp] using move _ _ (by omega) (by omega) g p

lemma local_congr (t u : ℕ) (p q : ℤ × ℤ)
    (same : p ∈ gen t ↔ q ∈ gen u)
    (adj : ∀ d ∈ knight, p+d ∈ gen t ↔ q+d ∈ gen u) :
    p ∈ gen (t+1) ↔ q ∈ gen (u+1) := by
  rw [birth_iff, birth_iff, same]
  have e : ((nbrs p).filter (fun a => a ∈ gen t)).card =
      ((nbrs q).filter (fun a => a ∈ gen u)).card := by
    apply Finset.card_bij (fun a _ => q+(a-p))
    · intro a ha
      obtain ⟨h,h'⟩ := Finset.mem_filter.mp ha
      rw [mem_nbrs] at h
      rw [Finset.mem_filter, mem_nbrs, add_sub_cancel_left]
      exact ⟨h, (adj _ h).mp (by rwa [show p+(a-p)=a by abel])⟩
    · intro a _ b _ hab
      exact sub_left_inj.mp (add_left_cancel hab)
    · intro b hb
      obtain ⟨h,h'⟩ := Finset.mem_filter.mp hb
      rw [mem_nbrs] at h
      refine ⟨p+(b-q), ?_, by abel⟩
      rw [Finset.mem_filter, mem_nbrs, add_sub_cancel_left]
      exact ⟨h, (adj _ h).mpr (by rwa [show q+(b-q)=b by abel])⟩
  rw [e]

/-- A fixed offset from the moving tip has a power of two as an eventual period. -/
lemma corner_period (h : ℕ) (x y : ℤ) (hd : -(2*x+y) < (h:ℤ))
    (n : ℕ) (hn : 2^h ≤ n+1) :
    (2*(n:ℤ)+x,(n:ℤ)+y) ∈ gen n ↔
      (2*((n+2^h:ℕ):ℤ)+x, ((n+2^h:ℕ):ℤ)+y) ∈ gen (n+2^h) := by
  induction h generalizing x y n with
  | zero =>
    have out (t : ℕ) : (2*(t:ℤ)+x,(t:ℤ)+y) ∉ gen t := by
      intro hp
      have a := x_bound hp
      have b := sum_bound hp
      dsimp only at a b
      omega
    exact iff_of_false (out n) (out _)
  | succ h ih =>
    rw [pow_succ, Nat.mul_comm (2^h)] at hn ⊢
    apply drive (fun t => (2*(t:ℤ)+x,(t:ℤ)+y) ∈ gen t) (2^h) _ n hn
    intro a b ha hab he
    have low (u v : ℤ) (hv : 2*x+y < 2*u+v) :
        (2*(a:ℤ)+u,(a:ℤ)+v) ∈ gen a ↔ (2*(b:ℤ)+u,(b:ℤ)+v) ∈ gen b := by
      rcases hab with rfl | rfl
      · exact ih u v (by omega) a ha
      · exact (ih u v (by omega) a ha).trans (ih u v (by omega) _ (by omega))
    apply local_congr
    · have stay (t : ℕ) :
          (2*((t+1:ℕ):ℤ)+x,((t+1:ℕ):ℤ)+y) =
          (2*(t:ℤ)+(x+2),(t:ℤ)+(y+1)) := by
        apply Prod.ext <;> dsimp only <;> omega
      rw [stay, stay]
      exact low _ _ (by omega)
    rintro ⟨i,j⟩ hij
    have shift (t : ℕ) :
        (2*((t+1:ℕ):ℤ)+x,((t+1:ℕ):ℤ)+y)+(i,j) =
        (2*(t:ℤ)+(x+2+i),(t:ℤ)+(y+1+j)) := by
      apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> omega
    rw [shift, shift]
    by_cases h0 : i = -2 ∧ j = -1
    · obtain ⟨rfl,rfl⟩ := h0
      simpa using he
    apply low
    rw [knight_mem] at hij
    simp only [Prod.mk.injEq] at hij
    omega

/-- Localization, once true in one column, propagates to all later columns. -/
lemma propagate (k j D : ℕ)
    (h : ∀ x y : ℤ, (x,y) ∈ gen (2^k+j) \ gen (2^k+j-1) →
      ∃ d ∈ knight, |x-(2:ℤ)^k*d.1| ≤ (D:ℤ) ∧ |y-(2:ℤ)^k*d.2| ≤ (D:ℤ)) :
    ∀ x y : ℤ, (x,y) ∈ gen (2^k+(j+1)) \ gen (2^k+(j+1)-1) →
      ∃ d ∈ knight, |x-(2:ℤ)^k*d.1| ≤ ((D+2:ℕ):ℤ) ∧
        |y-(2:ℤ)^k*d.2| ≤ ((D+2:ℕ):ℤ) := by
  intro x y hp
  have pos := Nat.one_le_two_pow (n:=k)
  obtain ⟨t,ht⟩ : ∃ t : ℕ, 2^k+j=t+1 := ⟨2^k+j-1, by omega⟩
  rw [← Nat.add_assoc,ht,Nat.add_sub_cancel] at hp
  obtain ⟨inh,off⟩ := Finset.mem_sdiff.mp hp
  obtain h0 | ⟨⟨⟨a,b⟩,ha,hb⟩,_⟩ := (mem_gen_succ _ _).mp inh
  · exact (off h0).elim
  have pa := parent_new hp ha hb
  obtain ⟨d,hd,hx,hy⟩ := h a b (by simpa only [ht,Nat.add_sub_cancel] using pa)
  refine ⟨d,hd,?_⟩
  rw [mem_nbrs'] at hb
  simp only [abs_le] at hx hy ⊢
  rcases hb with g|g|g|g|g|g|g|g <;> omega

lemma octant_bound (k D : ℕ) (large : 2*D < 2^k) (x y : ℤ)
    (hy : 0 < y) (hx : y < x)
    (near : ∃ d ∈ knight, |x-(2:ℤ)^k*d.1| ≤ (D:ℤ) ∧ |y-(2:ℤ)^k*d.2| ≤ (D:ℤ)) :
    |x-2*(2:ℤ)^k| ≤ (D:ℤ) ∧ |y-(2:ℤ)^k| ≤ (D:ℤ) := by
  have big : 2*(D:ℤ) < (2:ℤ)^k := by exact_mod_cast large
  obtain ⟨d,hd,hx',hy'⟩ := near
  rcases (knight_mem _).mp hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [mul_neg, mul_one, abs_le] at hx' hy' ⊢ <;> omega

lemma shift_mem (n k : ℕ) (x y : ℤ)
    (hn : 2^k ≤ n+1) (hd : 5*(n:ℤ)-(2*x+y) < (k:ℤ)) :
    (x,y) ∈ gen n ↔ (2*(2:ℤ)^k+x,(2:ℤ)^k+y) ∈ gen (n+2^k) := by
  have h := corner_period k (x-2*(n:ℤ)) (y-(n:ℤ)) (by omega) n hn
  have e : ((n+2^k:ℕ):ℤ) = (n:ℤ)+(2:ℤ)^k := by simp
  rw [e] at h
  rw [show 2*(n:ℤ)+(x-2*(n:ℤ)) = x by omega, show (n:ℤ)+(y-(n:ℤ)) = y by omega,
      show 2*((n:ℤ)+(2:ℤ)^k)+(x-2*(n:ℤ)) = 2*(2:ℤ)^k+x by omega,
      show (n:ℤ)+(2:ℤ)^k+(y-(n:ℤ)) = (2:ℤ)^k+y by omega] at h
  exact h

lemma shift_birth (k j D : ℕ) (hk : 3*D+5*j < k)
    (x y : ℤ) (hx : |x-2*(2:ℤ)^k| ≤ (D:ℤ)) (hy : |y-(2:ℤ)^k| ≤ (D:ℤ)) :
    (x,y) ∈ gen (2^k+j) \ gen (2^k+j-1) ↔
    (2*(2:ℤ)^k+x,(2:ℤ)^k+y) ∈ gen (2^(k+1)+j) \ gen (2^(k+1)+j-1) := by
  have c : ((2^k:ℕ):ℤ) = (2:ℤ)^k := by simp
  have hp := Nat.one_le_two_pow (n:=k)
  simp only [abs_le] at hx hy
  rw [Finset.mem_sdiff, Finset.mem_sdiff,
      shift_mem (2^k+j) k x y (by omega) (by omega),
      shift_mem (2^k+j-1) k x y (by omega) (by omega),
      pow_succ (2:ℕ) k, show 2^k+j+2^k = 2^k*2+j by omega,
      show 2^k+j-1+2^k = 2^k*2+j-1 by omega]

lemma row_card (k j : ℕ) : row k j =
    ((gen (2^k+j) \ gen (2^k+j-1)).filter (fun p => 0<p.2 ∧ p.2<p.1)).card := by
  rw [row_eq]
  have h := Nat.one_le_two_pow (n:=k)
  obtain ⟨t,ht⟩ : ∃ t : ℕ, 2^k+j=t+1 := ⟨2^k+j-1, by omega⟩
  rw [ht, Nat.add_sub_cancel, sector_count]
  omega
lemma stabilized (j D K : ℕ)
    (h : ∀ k ≥ K, ∀ x y : ℤ, (x,y) ∈ gen (2^k+j) \ gen (2^k+j-1) →
      ∃ d ∈ knight, |x-(2:ℤ)^k*d.1| ≤ (D:ℤ) ∧ |y-(2:ℤ)^k*d.2| ≤ (D:ℤ)) :
    ∃ L : ℕ, ∀ k ≥ L, row k j = limSeq j := by
  let L := K+3*D+5*j+1
  have near (k : ℕ) (hk : k ≥ L) (x y : ℤ) (hp : (x,y) ∈ gen (2^k+j) \ gen (2^k+j-1))
      (hy : 0 < y) (hx : y < x) :
      |x-2*(2:ℤ)^k| ≤ (D:ℤ) ∧ |y-(2:ℤ)^k| ≤ (D:ℤ) := by
    have := Nat.lt_two_pow_self (n:=k)
    unfold L at hk
    exact octant_bound k D (by omega) x y hy hx (h k (by omega) x y hp)
  have succ (k : ℕ) (hk : k ≥ L) : row k j = row (k+1) j := by
    have hkd : 3*D+5*j < k := by unfold L at hk; omega
    have hp : 2*(D:ℤ) < (2:ℤ)^k := by
      exact_mod_cast (show 2*D < 2^k by have := Nat.lt_two_pow_self (n:=k); omega)
    rw [row_card,row_card]
    refine Finset.card_bij (fun p _ => (2*(2:ℤ)^k+p.1,(2:ℤ)^k+p.2)) ?_ ?_ ?_
    · rintro ⟨x,y⟩ hxy
      obtain ⟨hb,hy,hx⟩ := Finset.mem_filter.mp hxy
      obtain ⟨u,v⟩ := near k hk x y hb hy hx
      exact Finset.mem_filter.mpr ⟨(shift_birth k j D hkd x y u v).mp hb,by dsimp only; omega⟩
    · rintro ⟨x,y⟩ _ ⟨x',y'⟩ _ e
      simp only [Prod.mk.injEq] at e ⊢
      omega
    · rintro ⟨x,y⟩ hxy
      obtain ⟨hb,hy,hx⟩ := Finset.mem_filter.mp hxy
      obtain ⟨u,v⟩ := near (k+1) (by omega) x y hb hy hx
      rw [pow_succ] at u v
      have u' : |(x-2*(2:ℤ)^k)-2*(2:ℤ)^k| ≤ (D:ℤ) := by
        simp only [abs_le] at u ⊢; omega
      have v' : |(y-(2:ℤ)^k)-(2:ℤ)^k| ≤ (D:ℤ) := by
        simp only [abs_le] at v ⊢; omega
      refine ⟨(x-2*(2:ℤ)^k,y-(2:ℤ)^k),Finset.mem_filter.mpr ⟨?_,?_⟩,?_⟩
      · apply (shift_birth k j D hkd _ _ u' v').mpr
        rwa [show 2*(2:ℤ)^k+(x-2*(2:ℤ)^k)=x by omega,
          show (2:ℤ)^k+(y-(2:ℤ)^k)=y by omega]
      · simp only [abs_le] at u v
        dsimp only
        omega
      · simp only [Prod.mk.injEq]; omega
  have same (k : ℕ) (hk : k ≥ L) : row k j = row L j := by
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ k hk ih => exact (succ k hk).symm.trans ih
  have ex : ∃ c : ℕ, ∃ t : ℕ, ∀ k ≥ t, row k j = c := ⟨row L j,L,same⟩
  rw [limSeq, dif_pos ex]
  exact Classical.choose_spec ex

lemma later (loc : H1) :
    ∃ J : ℕ, ∀ j ≥ J, ∃ L : ℕ, ∀ k ≥ L, row k j = limSeq j := by
  obtain ⟨J,D,K,h⟩ := loc
  refine ⟨J, ?_⟩
  intro j hj
  have e : ∃ R : ℕ, ∀ k ≥ K, ∀ x y : ℤ, (x,y) ∈ gen (2^k+j) \ gen (2^k+j-1) →
      ∃ d ∈ knight, |x-(2:ℤ)^k*d.1| ≤ (R:ℤ) ∧ |y-(2:ℤ)^k*d.2| ≤ (R:ℤ) := by
    induction j, hj using Nat.le_induction with
    | base => exact ⟨D,h⟩
    | succ j _ ih =>
      obtain ⟨R,g⟩ := ih
      exact ⟨R+2,fun k hk => propagate k j R (g k hk)⟩
  obtain ⟨R,g⟩ := e
  exact stabilized j R K g
/-- Four copies per orbit plus an extra one for a subfamily.
    The second and third inequalities feed this subfamily in two steps. -/
lemma count_orbits (S U : Finset (ℤ × ℤ)) (Q T : ℤ)
    (hs : ∀ a b : ℤ, (a,b) ∈ S → 0 < b ∧ b < a)
    (hit : ∀ a b : ℤ, (a,b) ∈ S → ∀ x y : ℤ,
      ((x,y) = (a,b) ∨ (x,y) = (b,a) ∨ (x,y) = (a,-b) ∨
       (x,y) = (b,-a) ∨ (x,y) = (-b,a)) →
      (0 ≤ 2*x+y ∨ 3*Q ≤ x+2*y) → (2*T+x,T+y) ∈ U) :
    4*S.card + (S.filter (fun p => p.1<2*p.2 ∧ 3*Q≤2*p.1-p.2)).card ≤ U.card ∧
    S.card ≤ (U.filter (fun p => p.1<2*p.2)).card ∧
    (S.filter (fun p => p.1<2*p.2)).card ≤
      (U.filter (fun p => p.1<2*p.2 ∧ 3*T≤2*p.1-p.2)).card := by
  let R (p : ℤ × ℤ) : Finset (ℤ × ℤ) :=
    insert p (insert (p.2,p.1) (insert (p.1,-p.2)
      (if p.1<2*p.2 then
        (if 3*Q≤2*p.1-p.2 then {(p.2,-p.1),(-p.2,p.1)} else {(p.2,-p.1)})
       else {(-p.2,p.1)})))
  have size (p : ℤ × ℤ) (hp : p ∈ S) :
      (R p).card = 4 + if p.1<2*p.2 ∧ 3*Q≤2*p.1-p.2 then 1 else 0 := by
    obtain ⟨a,b⟩ := p
    have := hs a b hp
    dsimp only [R]
    split_ifs <;>
      repeat' rw [Finset.card_insert_of_notMem (by
        simp only [Finset.mem_insert, Finset.mem_singleton,
          Prod.mk.injEq]; omega)]
    all_goals simp only [Finset.card_singleton] <;> omega
  have info {a b x y : ℤ} (h : (a,b) ∈ S) (v : (x,y) ∈ R (a,b)) :
      ((x,y) = (a,b) ∨ (x,y) = (b,a) ∨ (x,y) = (a,-b) ∨
       (x,y) = (b,-a) ∨ (x,y) = (-b,a)) ∧ (0 ≤ 2*x+y ∨ 3*Q ≤ x+2*y) := by
    have := hs a b h
    dsimp only [R] at v
    split_ifs at v <;>
      simp only [Finset.mem_insert, Finset.mem_singleton,
        Prod.mk.injEq] at v ⊢ <;> omega
  have recover {p z : ℤ × ℤ} (hp : p ∈ S) (hz : z ∈ R p) :
      (max |z.1| |z.2|, min |z.1| |z.2|) = p := by
    obtain ⟨a,b⟩ := p
    obtain ⟨x,y⟩ := z
    have ⟨hb,ha⟩ := hs a b hp
    have h := (info hp hz).1
    rcases h with e|e|e|e|e <;> rw [e] <;>
      simp [abs_of_pos hb, abs_of_pos (lt_trans hb ha), max_eq_left ha.le, max_eq_right ha.le,
        min_eq_left ha.le, min_eq_right ha.le]
  have dis : (S : Set (ℤ × ℤ)).PairwiseDisjoint R := by
    intro p hp z hz hne
    apply Finset.disjoint_left.mpr
    intro v hv hw
    exact hne ((recover hp hv).symm.trans (recover hz hw))
  refine ⟨?_,?_,?_⟩
  · have total : (S.biUnion R).card = 4*S.card +
        (S.filter (fun p => p.1<2*p.2 ∧ 3*Q≤2*p.1-p.2)).card := by
      rw [Finset.card_biUnion dis, Finset.sum_congr rfl size, Finset.sum_add_distrib,
        Finset.card_filter]
      simp only [Finset.sum_const, smul_eq_mul, mul_comm]
    rw [← total]
    apply Finset.card_le_card_of_injOn (fun p => (2*T+p.1,T+p.2))
    · rintro ⟨x,y⟩ hv
      obtain ⟨⟨a,b⟩,hp,hz⟩ := Finset.mem_biUnion.mp hv
      exact hit a b hp x y (info hp hz).1 (info hp hz).2
    · rintro ⟨a,b⟩ _ ⟨c,d⟩ _ e
      simp only [Prod.mk.injEq] at e ⊢
      omega
  · apply Finset.card_le_card_of_injOn (fun p => (2*T+p.2,T+p.1))
    · rintro ⟨a,b⟩ h
      have := hs a b h
      refine Finset.mem_filter.mpr ⟨hit a b h b a (Or.inr (Or.inl rfl)) (by omega),?_⟩
      dsimp only
      omega
    · rintro ⟨a,b⟩ _ ⟨c,d⟩ _ e
      simp only [Prod.mk.injEq] at e ⊢
      omega
  · apply Finset.card_le_card_of_injOn (fun p => (2*T+p.1,T+p.2))
    · rintro ⟨a,b⟩ h
      obtain ⟨h,h'⟩ := Finset.mem_filter.mp h
      have := hs a b h
      refine Finset.mem_filter.mpr ⟨hit a b h a b (Or.inl rfl) (by omega),?_⟩
      dsimp only at h' ⊢
      omega
    · rintro ⟨a,b⟩ _ ⟨c,d⟩ _ e
      simp only [Prod.mk.injEq] at e ⊢
      omega

lemma amplify (copy : H2) (m k j : ℕ) (hm : 3 ≤ m)
    (hj : 3*j+1=4*4^m) (ht : 4*4^m≤2^k) :
    let S := (gen j \ gen (j-1)).filter (fun p => 0<p.2 ∧ p.2<p.1)
    let U := (gen (2^k+j) \ gen (2^k+j-1)).filter (fun p => 0<p.2 ∧ p.2<p.1)
    4*S.card + (S.filter (fun p => p.1<2*p.2 ∧ 3*(4:ℤ)^m≤2*p.1-p.2)).card ≤ U.card ∧
    S.card ≤ (U.filter (fun p => p.1<2*p.2)).card ∧
    (S.filter (fun p => p.1<2*p.2)).card ≤
      (U.filter (fun p => p.1<2*p.2 ∧ 3*(2:ℤ)^k≤2*p.1-p.2)).card := by
  intro S U
  refine count_orbits S U ((4:ℤ)^m) ((2:ℤ)^k) (fun _ _ h => (Finset.mem_filter.mp h).2) ?_
  intro a b hab x y hor hreg
  obtain ⟨hb,_⟩ := Finset.mem_filter.mp hab
  have he : (x,y) ∈ gen j \ gen (j-1) := by
    rcases hor with e|e|e|e|e <;> rw [e] <;>
      simp only [Finset.mem_sdiff, gen_ny, gen_nx] at hb ⊢
    all_goals first | exact hb | rw [gen_sw j a b,gen_sw (j-1) a b]; exact hb
  refine Finset.mem_filter.mpr ⟨copy m k j hm hj ht x y he hreg, ?_⟩
  have e := (Finset.mem_sdiff.mp he).1
  have en : (x,-y) ∈ gen j := (gen_ny j x y).mpr e
  have e' : (-x,y) ∈ gen j := (gen_nx j x y).mpr e
  have ly := x_bound ((gen_sw _ _ _).mpr en)
  have ld := sum_bound e'
  have hj' : 3*(j:ℤ) < (2:ℤ)^k := by
    exact_mod_cast (show 3*j < 2^k by omega)
  dsimp only at ly ld ⊢
  omega

lemma scale (copy : H2) (m j : ℕ) (hm : 3 ≤ m) (hj : 3*j+1 = 4*4^m) :
    let S (i : ℕ) := (gen i \ gen (i-1)).filter (fun p => 0<p.2 ∧ p.2<p.1)
    ∃ u : ℕ, 3*u+1 = 4*4^(m+1) ∧
      4*(S j).card + ((S j).filter (fun p => p.1<2*p.2 ∧ 3*(4:ℤ)^m≤2*p.1-p.2)).card ≤
        (S u).card ∧
      (S j).card ≤ ((S u).filter (fun p => p.1<2*p.2)).card ∧
      ((S j).filter (fun p => p.1<2*p.2)).card ≤
        ((S u).filter (fun p => p.1<2*p.2 ∧ 3*(4:ℤ)^(m+1)≤2*p.1-p.2)).card := by
  intro S
  let k := 2*(m+1)
  have e : (2:ℕ)^k = 4^(m+1) := by
    unfold k
    rw [pow_mul]
    rfl
  have E : (2:ℤ)^k = 4^(m+1) := by exact_mod_cast e
  have et : (2:ℕ)^k = 4*4^m := by rw [e,pow_succ,mul_comm]
  refine ⟨2^k+j,by rw [pow_succ]; omega,?_⟩
  have g := amplify copy m k j hm hj et.ge
  dsimp only at g
  rw [E] at g
  exact g

/-- After three rounds the scale is multiplied by 64 and
    the count is multiplied by at least 65. -/
lemma triple (copy : H2) (m j : ℕ) (hm : 3 ≤ m) (hj : 3*j+1 = 4*4^m) :
    let S (i : ℕ) := (gen i \ gen (i-1)).filter (fun p => 0<p.2 ∧ p.2<p.1)
    ∃ u : ℕ, 3*u+1 = 4*4^(m+3) ∧ 65*(S j).card ≤ (S u).card := by
  intro S
  obtain ⟨a,ha,pa,qa,_⟩ := scale copy m j hm hj
  obtain ⟨b,hb,pb,_,rb⟩ := scale copy (m+1) a (by omega) ha
  obtain ⟨c,hc,pc,_⟩ := scale copy (m+2) b (by omega) hb
  refine ⟨c,hc,?_⟩
  have arith {w x y z u v g f : ℕ} (a : 4*w+u≤x) (b : w≤g)
      (c : 4*x+v≤y) (d : g≤f) (e : 4*y+f≤z) : 65*w≤z := by omega
  exact arith pa qa pb rb pc

lemma at_least_one (j : ℕ) (hj : 0<j) :
    1 ≤ ((gen j \ gen (j-1)).filter (fun p => 0<p.2 ∧ p.2<p.1)).card := by
  apply Finset.card_pos.mpr
  refine ⟨(2*(j:ℤ),(j:ℤ)), Finset.mem_filter.mpr ⟨tip_born j hj,?_⟩⟩
  dsimp only
  omega

lemma many (copy : H2) (r : ℕ) :
    ∃ m j : ℕ, 3 ≤ m ∧ 3*j+1 = 4*4^m ∧ 3*j+1 = 256*64^r ∧
      65^r ≤ ((gen j \ gen (j-1)).filter (fun p => 0<p.2 ∧ p.2<p.1)).card := by
  induction r with
  | zero =>
    refine ⟨3,85,by decide,by decide,by decide,?_⟩
    rw [pow_zero]
    exact at_least_one 85 (by decide)
  | succ r ih =>
    obtain ⟨m,j,hm,hj,hs,hb⟩ := ih
    obtain ⟨u,hu,hc⟩ := triple copy m j hm hj
    refine ⟨m+3,u,by omega,hu,?_,?_⟩
    · rw [pow_add] at hu
      rw [pow_succ]
      omega
    · rw [pow_succ, Nat.mul_comm]
      exact (Nat.mul_le_mul_left 65 hb).trans hc

/-- H2 alone supplies unbounded ratios uniformly through the tails of rows.
    No existence of a limiting entry is needed for this part. -/
lemma uniform (copy : H2) (C : ℚ) (J : ℕ) :
    ∃ j : ℕ, J ≤ j ∧ 0 < j ∧ ∀ k : ℕ, 3*j < 2^k → C < (row k j : ℚ) / j := by
  obtain ⟨r₀,hr₀⟩ := pow_unbounded_of_one_lt (256*C) (show (1:ℚ) < 65/64 by norm_num)
  let r := max r₀ J
  have hr : 256*C < ((65:ℚ)/64)^r :=
    hr₀.trans_le (pow_le_pow_right₀ (by norm_num) (le_max_left _ _))
  obtain ⟨m,j,hm,hj,hs,hb⟩ := many copy r
  have h₀ : J < 64^r :=
    (le_max_right r₀ J).trans_lt ((Nat.lt_two_pow_self (n:=r)).trans_le
      (Nat.pow_le_pow_left (by decide : (2:ℕ) ≤ 64) r))
  have jp : 0 < j := by omega
  refine ⟨j,by omega,jp,?_⟩
  intro k hk
  obtain ⟨u,_⟩ := amplify copy m k j hm hj (by omega)
  have f : 65^r ≤ row k j := by
    rw [row_card]
    omega
  calc
    C < (65:ℚ)^r / (256*64^r) := by
      rw [div_pow, lt_div_iff₀ (by positivity)] at hr
      rw [lt_div_iff₀ (by positivity)]
      linarith
    _ ≤ (row k j : ℚ) / j := by
      have u₁ : (65:ℚ)^r ≤ (row k j : ℚ) := by exact_mod_cast f
      have u₂ : (j:ℚ) ≤ 256*64^r := by exact_mod_cast (show j ≤ 256*64^r by omega)
      gcongr

end Corner

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a322049_c2.main := by
  intro h₁ h₂ C
  obtain ⟨J,g⟩ := Corner.later h₁
  obtain ⟨j,hj,hpos,H⟩ := Corner.uniform h₂ C J
  obtain ⟨L,hl⟩ := g j hj
  let k := L + 3*j
  have h := H k (by have := Nat.lt_two_pow_self (n:=k); unfold k at *; omega)
  rw [hl k (by unfold k; omega)] at h
  exact ⟨j,hpos,h⟩

end OMA.R_oeis_a322049_c2_R1
