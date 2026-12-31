import OMAReductions.R_arxiv_2509_02841_c2_R2_H2_R1_H2_R1_H2_R1

-- Step arxiv-2509.02841-c2.R2.H2.R1.H2.R1.H2.R1.H2: hypothesis H2 of reduction arxiv-2509.02841-c2.R2.H2.R1.H2.R1.H2.R1
-- Credit: @Aranduil

/-!
Partition colourings by orientation. Mark the size of the first colour
and a vertex of the last colour, then evaluate the remaining strict order
polynomial at minus one by finite differences. On the row side a single
nonsingleton chain survives after the source recurrence. This recovers
the hook coordinate, including the contribution from isolated vertices.
-/

open Finset
open scoped Classical
namespace TerminalRows
noncomputable section
variable {n : ℕ} {V : Type} [Fintype V]
abbrev P (n : ℕ) := Fin n →₀ ℕ
abbrev Rows (n : ℕ) := Fin n → Finset (Fin n)

def rank (s : Finset (Fin n)) (x : Fin n) : ℕ := (s.filter (· < x)).card
lemma rank_mono (s : Finset (Fin n)) : Monotone (rank s) := by
  intro i j h
  apply card_le_card
  intro u hu
  obtain ⟨hu,lt⟩ := mem_filter.mp hu
  exact mem_filter.mpr ⟨hu,lt.trans_le h⟩

lemma rank_strict {s : Finset (Fin n)} {x y : Fin n} (hx : x ∈ s) (h : x < y) :
    rank s x < rank s y := by
  apply card_lt_card
  refine ⟨fun z hz => ?_,fun hn => ?_⟩
  · obtain ⟨hz,lt⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨hz,lt.trans h⟩
  · exact lt_irrefl x (mem_filter.mp (hn (mem_filter.mpr ⟨hx,h⟩))).2

lemma rank_lt {s : Finset (Fin n)} {x : Fin n} (hx : x ∈ s) : rank s x < s.card := by
  exact card_lt_card ⟨filter_subset _ _,fun h => lt_irrefl x (mem_filter.mp (h hx)).2⟩

lemma rank_inj {s : Finset (Fin n)} {x y : Fin n} (hx : x ∈ s) (hy : y ∈ s)
    (h : rank s x = rank s y) : x = y := by
  rcases lt_trichotomy x y with h'|h'|h'
  · exact False.elim ((rank_strict hx h').ne h)
  · exact h'
  · exact False.elim ((rank_strict hy h').ne h.symm)

lemma rank_image (s : Finset (Fin n)) : s.image (rank s) = range s.card := by
  apply eq_of_subset_of_card_le
  · intro j hj
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
    exact mem_range.mpr (rank_lt hx)
  rw [card_range,card_image_iff.mpr (fun _ hx _ hy h => rank_inj hx hy h)]

lemma at_rank (s : Finset (Fin n)) {t : ℕ} (ht : t < s.card) :
    ∃ x ∈ s, rank s x = t := by
  apply mem_image.mp
  rw [rank_image]
  exact mem_range.mpr ht

def row (r : V → Fin n) (i : Fin n) : Finset V := univ.filter (fun v => r v = i)
def bands (r c : V → Fin n) : Rows n := fun i => (row r i).image c
def perm (r c : V → Fin n) : V → ℕ := fun x => rank (bands r c (r x)) (c x)
def content (c : V → Fin n) : P n := ∑ x, Finsupp.single (c x) 1
def total (f : Rows n) : P n := ∑ r, ∑ i ∈ f r, Finsupp.single i 1
def unique (r c : V → Fin n) : Prop := ∀ x y, r x = r y → c x = c y → x = y

lemma inside (r c : V → Fin n) (x : V) : c x ∈ bands r c (r x) := by
  exact mem_image.mpr ⟨x,by simp [row],rfl⟩

lemma origin {r c : V → Fin n} {i j : Fin n} :
    i ∈ bands r c j ↔ ∃ x, r x = j ∧ c x = i := by
  simp [bands,row]

lemma distinct {r c : V → Fin n} (h : unique r c) (j : Fin n) :
    Set.InjOn c ↑(row r j) := by
  intro x hx y hy he
  exact h x y ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) he

lemma nband {r c : V → Fin n} (h : unique r c) (j : Fin n) :
    (bands r c j).card = (row r j).card :=
  card_image_iff.mpr (distinct h j)

lemma total_content {r c : V → Fin n} (h : unique r c) :
    total (bands r c) = content c := by
  unfold total content bands
  have aux (i : Fin n) : (∑ j ∈ (row r i).image c, Finsupp.single j (1 : ℕ)) =
      ∑ v ∈ row r i, Finsupp.single (c v) (1 : ℕ) :=
    sum_image (distinct h i)
  simp_rw [aux]
  exact sum_fiberwise _ _ _

lemma total_eval (f : Rows n) (i : Fin n) :
    total f i = (univ.filter fun j => i ∈ f j).card := by
  simp only [total,Finsupp.finsetSum_apply,Finsupp.single_apply,sum_ite_eq',card_filter]

lemma perm_lt {r c : V → Fin n} {x y : V} (hr : r x = r y) :
    perm r c x < perm r c y ↔ c x < c y := by
  unfold perm
  rw [← hr]
  exact ⟨fun lt => lt_of_not_ge fun hn => lt.not_ge (rank_mono _ hn),rank_strict (inside r c x)⟩

lemma perm_surj {r c : V → Fin n} {j : Fin n} {t : ℕ} (hu : unique r c)
    (h : t < (row r j).card) : ∃ v, r v = j ∧ perm r c v = t := by
  rw [← nband hu j] at h
  obtain ⟨x,hx,hk⟩ := at_rank _ h
  obtain ⟨v,hv,rfl⟩ := origin.mp hx
  exact ⟨v,hv,by simpa only [perm,hv] using hk⟩

lemma recolour {r c : V → Fin n} {f : Rows n} (hu : unique r c)
    (hs : ∀ i, (f i).card = (row r i).card) :
    ∃ b : V → Fin n, bands r b = f ∧ perm r b = perm r c := by
  have h (x : V) : ∃ i ∈ f (r x), rank (f (r x)) i = perm r c x := by
    apply at_rank
    rw [hs,← nband hu]
    exact rank_lt (inside r c x)
  choose b hb he using h
  have eq : bands r b = f := by
    funext j
    ext i
    constructor
    · intro hi
      obtain ⟨x,hx,rfl⟩ := origin.mp hi
      simpa only [hx] using hb x
    intro hi
    have ht := rank_lt hi
    rw [hs] at ht
    obtain ⟨x,hx,hp⟩ := perm_surj hu ht
    have h1 := he x
    have h2 := hb x
    rw [hx,hp] at h1
    rw [hx] at h2
    exact origin.mpr ⟨x,hx,rank_inj h2 hi h1⟩
  exact ⟨b,eq,by funext x; unfold perm; rw [eq]; exact he x⟩

def domain (I : Finset (Fin n)) (size : ℕ) (z : P n) : Prop :=
  (∀ i ∉ I, z i = 0) ∧ AntitoneOn z (I : Set (Fin n)) ∧ (∑ i ∈ I, z i) = size

def entry (I : Finset (Fin n)) (d z : P n) : ℕ :=
  ((univ.filter fun f : Rows n => ∀ j, f j ⊆ I ∧
    (f j).card = (I.filter fun i => j.val < z i).card).filter fun f => total f = d).card

lemma recover {r c b : V → Fin n} (hp : perm r c = perm r b) (hf : bands r c = bands r b) :
    c = b := by
  funext x
  have hh := congrFun hp x
  have ha := inside r c x
  unfold perm at hh
  rw [hf] at ha hh
  exact rank_inj ha (inside r b x) hh

def inv (e : V ↪ Fin n) (N : V → V → Prop) (c : V → Fin n) : ℕ :=
  ∑ x, ∑ y, if e x < e y ∧ (x ≠ y ∧ N x y) ∧ c y < c x then 1 else 0

def valid (I : Finset (Fin n)) (e : V ↪ Fin n) (g : V → Fin n)
    (N : V → V → Prop) (k : ℕ) : Finset (V → Fin n) :=
  univ.filter fun c =>
    (∀ x, c x ∈ I) ∧ (∀ x y, x ≠ y ∧ N x y → c x ≠ c y) ∧
    (∀ x y, e x < e y → g x = g y → c x < c y) ∧ inv e N c = k

def matched (I : Finset (Fin n)) (N : V → V → Prop) (c : V → Fin n) : Prop :=
  ∀ i ∈ I, ∀ j ∈ I, i.val + 1 = j.val →
    ∃ f : {x // c x = j} ↪ {x // c x = i}, ∀ x, x.val ≠ (f x).val ∧ N x.val (f x).val


end
end TerminalRows

/-!
A finite evaluation at minus one. The order can be any relation admitting
a strictly increasing ranking. No transitivity assumption is used.
-/
open Finset
open scoped Classical
noncomputable section
namespace Ends
variable {V : Type} [Fintype V]
def high (R : V → V → Prop) (s : Finset V) :=
  s.filter fun x => ∀ y ∈ s, ¬ R x y
def label (R : V → V → Prop) (s : Finset V) (m : ℕ) :=
  (Fintype.piFinset (fun _ : V => range (m+1))).filter fun f =>
    (∀ x, f x = 0 ↔ x ∉ s) ∧ (∀ x ∈ s, ∀ y ∈ s, R x y → f x < f y)

lemma mem_label {R : V → V → Prop} {s : Finset V} {m : ℕ} {f : V → ℕ} :
    f ∈ label R s m ↔ (∀ x, f x ≤ m) ∧ (∀ x, f x = 0 ↔ x ∉ s) ∧
      (∀ x ∈ s, ∀ y ∈ s, R x y → f x < f y) := by
  simp only [label, mem_filter, Fintype.mem_piFinset,mem_range,Nat.lt_succ_iff]

lemma remove_top (R : V → V → Prop) (s : Finset V) (m : ℕ) :
    (#(label R s (m+1)) : ℤ) =
      ∑ A ∈ (high R s).powerset, (#(label R (s \ A) m) : ℤ) := by
  let top := fun f : V → ℕ => s.filter fun x => f x = m+1
  have good : ∀ f ∈ label R s (m+1), top f ∈ (high R s).powerset := by
    intro f hf
    obtain ⟨le,_,mono⟩ := mem_label.mp hf
    apply mem_powerset.mpr
    intro x hx
    obtain ⟨hs,eq⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨hs, fun y hy h => ?_⟩
    exact (le y).not_gt (eq ▸ mono x hs y hy h)
  have cut := sum_fiberwise_of_maps_to good (fun _ => (1:ℤ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at cut
  rw [← cut]
  apply sum_congr rfl
  intro A hA
  have sub : A ⊆ high R s := mem_powerset.mp hA
  have hs : A ⊆ s := sub.trans (filter_subset _ _)
  apply congrArg Nat.cast
  apply card_bij' (fun f _ x => if x ∈ A then 0 else f x)
    (fun f _ x => if x ∈ A then m+1 else f x)
  · intro f hf
    obtain ⟨hf,he⟩ := mem_filter.mp hf
    obtain ⟨le,h0,mono⟩ := mem_label.mp hf
    refine mem_label.mpr ⟨fun x => ?_,fun x => ?_,fun x hx y hy h => ?_⟩
    · split
      · exact Nat.zero_le _
      · rename_i h
        have hn : f x ≠ m+1 := by
          intro e
          have sx : x ∈ s := by
            by_contra bad
            exact Nat.succ_ne_zero m (e.symm.trans ((h0 x).mpr bad))
          exact h (he ▸ (show x ∈ top f from mem_filter.mpr ⟨sx,e⟩))
        exact Nat.le_of_lt_succ (lt_of_le_of_ne (le x) hn)
    · by_cases h : x ∈ A <;> simp [h,h0 x]
    · rw [if_neg (mem_sdiff.mp hx).2, if_neg (mem_sdiff.mp hy).2]
      exact mono x (mem_sdiff.mp hx).1 y (mem_sdiff.mp hy).1 h
  · intro f hf
    obtain ⟨le,h0,mono⟩ := mem_label.mp hf
    refine mem_filter.mpr ⟨mem_label.mpr ⟨fun x => ?_,fun x => ?_,
      fun x hx y hy h => ?_⟩, ?_⟩
    · split
      · exact le_rfl
      · exact (le x).trans (Nat.le_succ m)
    · by_cases h : x ∈ A
      · simp [h,hs h]
      simp [h,h0 x]
    · have hnx : x ∉ A := fun ha => (mem_filter.mp (sub ha)).2 y hy h
      rw [if_neg hnx]
      split
      · exact Nat.lt_succ_of_le (le x)
      · rename_i hny
        exact mono x (mem_sdiff.mpr ⟨hx,hnx⟩) y (mem_sdiff.mpr ⟨hy,hny⟩) h
    · ext x
      by_cases h : x ∈ A
      · simp [top,h,hs h]
      simp [top,h,(Nat.lt_succ_of_le (le x)).ne]
  · intro f hf
    funext x
    by_cases h : x ∈ A
    · have he := (mem_filter.mp hf).2
      have hh : x ∈ top f := he.symm ▸ h
      simp [h,(mem_filter.mp hh).2]
    simp [h]
  · intro f hf
    funext x
    by_cases h : x ∈ A
    · have hf0 : f x = 0 := (mem_label.mp hf).2.1 x |>.mpr (by simp [h])
      simp [h,hf0]
    simp [h]

def test : ℕ → (ℕ → ℤ) →ₗ[ℤ] ℤ
  | 0 => LinearMap.proj 0
  | k+1 => (LinearMap.proj 0 + test k) - (test k).comp
      ({ toFun := fun f m => f (m+1)
         map_add' := by intros; rfl
         map_smul' := by intros; rfl } : (ℕ → ℤ) →ₗ[ℤ] (ℕ → ℤ))

omit [Fintype V] in
lemma sign_sub {s A : Finset V} (ha : A ⊆ s) :
    (-1:ℤ)^#(s \ A) = (-1:ℤ)^#s * (-1:ℤ)^#A := by
  have e : #s = #(s \ A) + #A := by
    rw [card_sdiff_of_subset ha, Nat.sub_add_cancel (card_le_card ha)]
  conv_rhs => lhs; rw [e,pow_add]
  rw [mul_assoc, ← mul_pow]
  simp

lemma minus_one (R : V → V → Prop) (s : Finset V)
    (rank : V → ℕ) (h : ∀ x y, R x y → rank x < rank y)
    (k : ℕ) (hk : #s ≤ k) :
    test k (fun m => (#(label R s m) : ℤ)) = (-1:ℤ)^#s := by
  induction k generalizing s with
  | zero =>
    have : s = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero hk)
    subst s
    have eq : label R ∅ 0 = {fun _ => 0} := by
      ext f
      simp only [mem_label,mem_singleton]
      exact ⟨fun h => funext (fun x => Nat.eq_zero_of_le_zero (h.1 x)), by rintro rfl; simp⟩
    rw [test]
    change (#(label R ∅ 0) : ℤ) = _
    simp [eq]
  | succ k ih =>
    let T := (high R s).powerset
    let a := fun s : Finset V => fun m => (#(label R s m) : ℤ)
    have h0 : ∅ ∈ T := mem_powerset.mpr (empty_subset _)
    have eq : (fun m => a s (m+1)) = ∑ A ∈ T, a (s \ A) := by
      funext m
      rw [Finset.sum_apply]
      exact remove_top R s m
    rw [test]
    change a s 0 + test k (a s) - test k (fun m => a s (m+1)) = _
    rw [eq,map_sum,← sum_erase_add _ _ h0,sdiff_empty]
    have he : ∑ A ∈ T.erase ∅, test k (a (s \ A)) =
        ∑ A ∈ T.erase ∅, (-1:ℤ)^#s * (-1:ℤ)^#A := by
      apply sum_congr rfl
      intro A hA
      obtain ⟨hne,ha⟩ := mem_erase.mp hA
      have sub := (mem_powerset.mp ha).trans (filter_subset _ _)
      rw [← sign_sub sub]
      apply ih
      rw [card_sdiff_of_subset sub]
      have hpos := card_pos.mpr (nonempty_iff_ne_empty.mpr hne)
      omega
    rw [he,← mul_sum, sum_erase_eq_sub h0]
    by_cases hn : s.Nonempty
    · obtain ⟨x,hx,maxi⟩ := exists_max_image s rank hn
      have ht : (high R s).Nonempty :=
        ⟨x,mem_filter.mpr ⟨hx,fun y hy r => (maxi y hy).not_gt (h x y r)⟩⟩
      simp only [T,sum_powerset_neg_one_pow_card_of_nonempty ht,card_empty,pow_zero]
      have hh : label R s 0 = ∅ := by
        apply eq_empty_of_forall_notMem
        intro f hf
        obtain ⟨le,h0,_⟩ := mem_label.mp hf
        exact (h0 x).mp (Nat.eq_zero_of_le_zero (le x)) hx
      have hz : a s 0 = 0 := by simp [a,hh]
      rw [hz]
      ring
    · have hsmall : #s ≤ k := by simp [not_nonempty_iff_eq_empty.mp hn]
      have hi : test k (a s) = (-1:ℤ)^#s := ih s hsmall
      rw [hi]
      have he : a s 0 = 1 := by
        have e : label R ∅ 0 = {fun _ => 0} := by
          ext f
          simp only [mem_label,mem_singleton]
          exact ⟨fun h => funext (fun x => Nat.eq_zero_of_le_zero (h.1 x)), by rintro rfl; simp⟩
        simp [a,not_nonempty_iff_eq_empty.mp hn,e]
      rw [he]
      simp [T,high,not_nonempty_iff_eq_empty.mp hn]

end Ends
end

open Finset
open scoped Classical
noncomputable section
namespace Ends
variable {V : Type} [Fintype V]

omit [Fintype V] in
lemma mark_sign (s : Finset V) :
    ∑ A ∈ s.powerset, (#A : ℤ) * (-1:ℤ)^#A = if #s = 1 then -1 else 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hn ih =>
    rw [sum_powerset_insert hn,card_insert_of_notMem hn]
    have eq : ∑ A ∈ s.powerset, (#(insert x A) : ℤ) * (-1:ℤ)^#(insert x A) =
        ∑ A ∈ s.powerset, (-(#A : ℤ) * (-1:ℤ)^#A - (-1:ℤ)^#A) := by
      apply sum_congr rfl
      intro A hA
      rw [card_insert_of_notMem (fun h => hn (mem_powerset.mp hA h)),Nat.cast_succ,pow_succ]
      ring
    rw [eq,sum_sub_distrib,sum_powerset_neg_one_pow_card]
    simp only [neg_mul,sum_neg_distrib]
    by_cases h : s = ∅ <;> simp [h]

def low (R : V → V → Prop) : Finset V := high (fun x y => R y x) univ
def up (R : V → V → Prop) : Finset V := high R univ
def part (f : V → ℕ) (i : ℕ) : Finset V := univ.filter (fun x => f x = i)
def marked (R : V → V → Prop) (a m : ℕ) : ℤ :=
  ∑ f ∈ label R univ (m+2) with #(part f 1) = a, (#(part f (m+2)) : ℤ)
def markedCount (R : V → V → Prop) (a : ℕ) : ℕ :=
  #((powersetCard a (low R)).filter fun A => #(up R \ A) = 1)

lemma in_low {R : V → V → Prop} {x : V} :
    x ∈ low R ↔ ∀ y, ¬ R y x := by simp [low,high]
lemma in_up {R : V → V → Prop} {x : V} :
    x ∈ up R ↔ ∀ y, ¬ R x y := by simp [up,high]
lemma in_part {f : V → ℕ} {i : ℕ} {x : V} :
    x ∈ part f i ↔ f x = i := by simp [part]

set_option maxHeartbeats 800000 in
lemma assign (R : V → V → Prop) (m : ℕ) {A B : Finset V}
    (ha : A ⊆ low R) (hb : B ⊆ up R \ A) :
    #((label R univ (m+2)).filter fun f => part f 1 = A ∧ part f (m+2) = B) =
    #(label R ((univ \ A) \ B) m) := by
  have ba : ∀ {x}, x ∈ B → x ∉ A := fun {_} h => (mem_sdiff.mp (hb h)).2
  have ab : ∀ {x}, x ∈ A → x ∉ B := fun {_} h k => ba k h
  let X := (univ \ A) \ B
  have memX (x : V) : x ∈ X ↔ x ∉ A ∧ x ∉ B := by simp [X]
  let drop := fun (f : V → ℕ) x => if x ∈ X then f x - 1 else 0
  let lift := fun (f : V → ℕ) x => if x ∈ A then 1 else if x ∈ B then m+2 else f x+1
  have eligible (f : V → ℕ) (h : f ∈ label R univ (m+2))
      (s : part f 1 = A ∧ part f (m+2) = B) (x : V) (hx : x ∈ X) :
      1 < f x ∧ f x ≤ m+1 := by
    obtain ⟨le,h0,_⟩ := mem_label.mp h
    obtain ⟨na,nb⟩ := (memX x).mp hx
    rw [← s.1, in_part] at na
    rw [← s.2, in_part] at nb
    have ne : f x ≠ 0 := fun h => (h0 x).mp h (mem_univ x)
    specialize le x
    omega
  apply card_bij' (fun f _ => drop f) (fun f _ => lift f)
  · intro f hf
    obtain ⟨h,s⟩ := mem_filter.mp hf
    change drop f ∈ label R X m
    refine mem_label.mpr ⟨fun x => ?_,fun x => ?_,fun x hx y hy r => ?_⟩
    · by_cases hx : x ∈ X
      · simp only [drop,hx,if_true]
        have := eligible f h s x hx
        omega
      simp [drop,hx]
    · by_cases hx : x ∈ X
      · simp only [drop,hx,if_true,not_true_eq_false,iff_false]
        have := eligible f h s x hx
        omega
      simp only [drop,hx,if_false,not_false_eq_true]
    · have hlt := (mem_label.mp h).2.2 x (mem_univ _) y (mem_univ _) r
      have := eligible f h s x hx
      simp only [drop,hx,hy,if_true]
      omega
  · intro f hf
    obtain ⟨le,h0,mono⟩ := mem_label.mp hf
    have pos (x : V) (h : x ∈ X) : 0 < f x :=
      Nat.pos_of_ne_zero (fun e => (h0 x).mp e h)
    refine mem_filter.mpr ⟨mem_label.mpr ⟨fun x => ?_,fun x => ?_,
      fun x _ y _ r => ?_⟩, ?_, ?_⟩
    · have := le x
      simp only [lift]
      split_ifs <;> omega
    · constructor
      · intro ee
        unfold lift at ee
        split_ifs at ee
      · exact fun h => (h (mem_univ _)).elim
    · have ny : y ∉ A := fun h => in_low.mp (ha h) x r
      have nx : x ∉ B := fun h => in_up.mp (mem_sdiff.mp (hb h)).1 y r
      simp only [lift,ny,nx,if_false]
      by_cases ax : x ∈ A
      · by_cases by' : y ∈ B
        · simp [ax,by']
        have hp := pos y ((memX y).mpr ⟨ny,by'⟩)
        simp [ax,by',hp]
      by_cases by' : y ∈ B
      · have := le x
        simp only [ax,by',if_false,if_true]
        omega
      have lt := mono x ((memX x).mpr ⟨ax,nx⟩) y ((memX y).mpr ⟨ny,by'⟩) r
      simp [ax,by',lt]
    · ext x
      rw [in_part]
      by_cases ax : x ∈ A
      · simp [lift,ax]
      by_cases bx : x ∈ B
      · simp [lift,ax,bx]
      have hp := pos x ((memX x).mpr ⟨ax,bx⟩)
      simp [lift,ax,bx,hp.ne']
    · ext x
      rw [in_part]
      by_cases ax : x ∈ A
      · simp [lift,ax,ab ax]
      by_cases bx : x ∈ B
      · simp [lift,ax,bx]
      have := le x
      simp only [lift,ax,bx,if_false,iff_false]
      omega
  · intro f hf
    obtain ⟨h,s⟩ := mem_filter.mp hf
    funext x
    by_cases ax : x ∈ A
    · have e := in_part.mp (show x ∈ part f 1 by rw [s.1]; exact ax)
      simp [lift,ax,e]
    by_cases bx : x ∈ B
    · have e := in_part.mp (show x ∈ part f (m+2) by rw [s.2]; exact bx)
      simp [lift,ax,bx,e]
    have ex := (memX x).mpr ⟨ax,bx⟩
    have := eligible f h s x ex
    simp only [lift,drop,ex,ax,bx,if_false,if_true]
    omega
  · intro f hf
    funext x
    by_cases hx : x ∈ X
    · have ⟨ax,bx⟩ := (memX x).mp hx
      simp [drop,lift,hx,ax,bx]
    simp [drop,hx,(mem_label.mp hf).2.1 x |>.mpr hx]

end Ends
end

open Finset
open scoped Classical
noncomputable section
namespace Ends
variable {V : Type} [Fintype V]

lemma marked_eq (R : V → V → Prop) (a : ℕ) :
    marked R a =
      ∑ A ∈ powersetCard a (low R), ∑ B ∈ (up R \ A).powerset,
        (#B : ℤ) • (fun m => (#(label R ((univ \ A) \ B) m) : ℤ)) := by
  funext m
  let L := label R univ (m+2)
  let cut := fun f : V → ℕ => part f 1
  let peak := fun f : V → ℕ => part f (m+2)
  have hits : ∀ f ∈ L.filter (fun f => #(cut f) = a), cut f ∈ powersetCard a (low R) := by
    intro f hf
    obtain ⟨hl,sz⟩ := mem_filter.mp hf
    obtain ⟨_,h0,mono⟩ := mem_label.mp hl
    refine mem_powersetCard.mpr ⟨?_,sz⟩
    intro x hx
    apply in_low.mpr
    intro y r
    have e := in_part.mp hx
    have ly := mono y (mem_univ _) x (mem_univ _) r
    have ne : f y ≠ 0 := fun (e : f y = 0) => (h0 y).mp e (mem_univ y)
    omega
  unfold marked
  rw [← sum_fiberwise_of_maps_to hits, Finset.sum_apply]
  apply sum_congr rfl
  intro A ha
  have ⟨ha',sz⟩ := mem_powersetCard.mp ha
  let M := (L.filter (fun f => #(cut f) = a)).filter (fun f => cut f = A)
  have tops : ∀ f ∈ M, peak f ∈ (up R \ A).powerset := by
    intro f hf
    obtain ⟨h,eq⟩ := mem_filter.mp hf
    obtain ⟨le,_,mono⟩ := mem_label.mp (mem_filter.mp h).1
    apply mem_powerset.mpr
    intro x hx
    have he := in_part.mp hx
    refine mem_sdiff.mpr ⟨in_up.mpr (fun y r => ?_), fun hx => ?_⟩
    · have lt := mono x (mem_univ _) y (mem_univ _) r
      specialize le y
      omega
    · rw [← eq] at hx
      have := in_part.mp hx
      omega
  rw [← sum_fiberwise_of_maps_to tops, Finset.sum_apply]
  apply sum_congr rfl
  intro B hb
  let set := L.filter (fun f => cut f = A ∧ peak f = B)
  have e : M.filter (fun f => peak f = B) = set := by
    ext f
    simp only [M,set,mem_filter]
    aesop
  rw [e]
  have z : ∀ f ∈ set, (#(peak f) : ℤ) = (#B : ℤ) := by
    intro f hf
    rw [(mem_filter.mp hf).2.2]
  have q : #set = #(label R ((univ \ A) \ B) m) :=
    assign R m ha' (mem_powerset.mp hb)
  rw [sum_congr rfl z, sum_const, q]
  simp [mul_comm]

lemma marked_test (R : V → V → Prop) (rank : V → ℕ)
    (h : ∀ x y, R x y → rank x < rank y) (a : ℕ) :
    test (Fintype.card V-a-1) (marked R a) =
      -( (-1:ℤ)^(Fintype.card V - a)) * (markedCount R a : ℤ) := by
  rw [marked_eq,map_sum]
  unfold markedCount
  rw [← sum_boole (s := powersetCard a (low R)) (p := fun A => #(up R \ A) = 1),mul_sum]
  apply sum_congr rfl
  intro A hA
  have equ : #(univ \ A) = Fintype.card V - a := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,(mem_powersetCard.mp hA).2]
  rw [map_sum]
  trans ∑ B ∈ (up R \ A).powerset, (-1:ℤ)^(Fintype.card V-a) * ((#B:ℤ) * (-1:ℤ)^#B)
  · apply sum_congr rfl
    intro B hB
    have sb : B ⊆ univ \ A := (mem_powerset.mp hB).trans
      (sdiff_subset_sdiff (subset_univ _) (Subset.refl _))
    by_cases hn : B.Nonempty
    · have hsize : #((univ \ A) \ B) ≤ Fintype.card V - a - 1 := by
        rw [card_sdiff_of_subset sb,equ]
        have := card_pos.mpr hn
        omega
      rw [map_smul,minus_one R _ rank h _ hsize, sign_sub sb,equ]
      simp [mul_left_comm]
    rw [not_nonempty_iff_eq_empty.mp hn]
    simp
  rw [← mul_sum,mark_sign]
  split <;> simp

lemma test_eq {k : ℕ} {f g : ℕ → ℤ} (h : ∀ i ≤ k, f i = g i) :
    test k f = test k g := by
  induction k generalizing f g with
  | zero =>
    rw [test]
    exact h 0 le_rfl
  | succ k ih =>
    rw [test]
    change f 0 + test k f - test k (fun i => f (i+1)) =
      g 0 + test k g - test k (fun i => g (i+1))
    rw [h 0 (Nat.zero_le _),ih (f:=f) (g:=g) (fun i hi => h i (by omega))]
    congr 1
    exact ih (fun i hi => h (i+1) (by omega))

end Ends
end

open Finset TerminalRows
open scoped Classical
noncomputable section
namespace Ends
variable {n : ℕ} {V : Type} [Fintype V]
def paint (I : Finset (Fin n)) (R : V → V → Prop) : Finset (V → Fin n) :=
  univ.filter fun c => (∀ x, c x ∈ I) ∧ ∀ x y, R x y → c x < c y

lemma inside_paint {I : Finset (Fin n)} {R : V → V → Prop} {c : V → Fin n} :
    c ∈ paint I R ↔ (∀ x, c x ∈ I) ∧ ∀ x y, R x y → c x < c y := by
  simp [paint]

lemma eval_count (c : V → Fin n) (i : Fin n) :
    content c i = #(univ.filter fun x => c x = i) := by
  simp only [content,Finsupp.finsetSum_apply,Finsupp.single_apply,card_filter]

lemma nz (c : V → Fin n) (i : Fin n) :
    0 < content c i ↔ ∃ x, c x = i := by
  simp [eval_count,card_pos,Finset.Nonempty]

def issue (I : Finset (Fin n)) (a m : ℕ) (u v : Fin n) (d : P n) : ℤ :=
  if (∀ i, 0 < d i → rank I i < m+2) ∧ d u = a then d v else 0
def number (I : Finset (Fin n)) (c : V → Fin n) (x : V) := rank I (c x) + 1

lemma part_size {I : Finset (Fin n)} {c : V → Fin n} (hc : ∀ x, c x ∈ I)
    {i : Fin n} (hi : i ∈ I) :
    #(part (number I c) (rank I i+1)) = content c i := by
  rw [eval_count]
  congr 1
  ext x
  rw [in_part,mem_filter,number,Nat.add_right_cancel_iff]
  exact ⟨fun h => ⟨mem_univ _,rank_inj (hc x) hi h⟩, fun h => congrArg (rank I) h.2⟩

set_option maxHeartbeats 600000 in
lemma weighted (I : Finset (Fin n)) (R : V → V → Prop)
    (a m : ℕ) (u v : Fin n) (hu : u ∈ I) (hv : v ∈ I)
    (hu' : rank I u = 0) (hv' : rank I v = m+1) :
    ∑ c ∈ paint I R, issue I a m u v (content c) = marked R a m := by
  have bound : m+2 ≤ #I := by have := rank_lt hv; omega
  unfold issue marked
  rw [← sum_filter]
  apply sum_bij (fun c _ => number I c)
  · intro c hc
    obtain ⟨h,hc'⟩ := mem_filter.mp hc
    obtain ⟨pal,ord⟩ := inside_paint.mp h
    refine mem_filter.mpr ⟨mem_label.mpr ⟨fun x => ?_,fun x => ?_,fun x _ y _ he => ?_⟩,?_⟩
    · exact hc'.1 (c x) ((nz c _).mpr ⟨x,rfl⟩)
    · simp [number]
    · exact Nat.succ_lt_succ (rank_strict (pal x) (ord x y he))
    · have eq := part_size pal hu
      rw [hu'] at eq
      exact eq.trans hc'.2
  · intro c hc b hb eq
    funext x
    exact rank_inj ((inside_paint.mp (mem_filter.mp hc).1).1 x)
      ((inside_paint.mp (mem_filter.mp hb).1).1 x) (Nat.add_right_cancel (congrFun eq x))
  · intro f hf
    obtain ⟨hl,sz⟩ := mem_filter.mp hf
    obtain ⟨le,h0,mono⟩ := mem_label.mp hl
    have obtainVal (x : V) : ∃ i ∈ I, rank I i + 1 = f x := by
      have hp : f x ≠ 0 := fun h => (h0 x).mp h (mem_univ x)
      specialize le x
      obtain ⟨i,hi,eq⟩ := at_rank I (show f x - 1 < #I by omega)
      exact ⟨i,hi,by omega⟩
    choose c hc eq using obtainVal
    have e : number I c = f := funext eq
    refine ⟨c,mem_filter.mpr ⟨inside_paint.mpr ⟨hc,fun x y r => ?_⟩,fun i hi => ?_,?_⟩,e⟩
    · by_contra! h
      have lt := mono x (mem_univ _) y (mem_univ _) r
      rw [← eq x,← eq y] at lt
      exact lt.not_ge (Nat.add_le_add_right (rank_mono _ h) _)
    · obtain ⟨x,rfl⟩ := (nz c i).mp hi
      have lx := le x
      rw [← eq x] at lx
      exact lx
    · have ec := part_size hc hu
      rw [hu',e] at ec
      exact ec.symm.trans sz
  · intro c hc
    have eq := part_size (inside_paint.mp (mem_filter.mp hc).1).1 hv
    rw [hv'] at eq
    exact congrArg Nat.cast eq.symm

def orient (N : V → V → Prop) (c : V → Fin n) (x y : V) : Prop :=
  N x y ∧ c x < c y
omit [Fintype V] in
lemma mono_orient (N : V → V → Prop) (c : V → Fin n) :
    ∀ x y, orient N c x y → (c x).val < (c y).val := fun _ _ h => h.2

lemma fiber (I : Finset (Fin n)) (e : V ↪ Fin n) (g : V → Fin n)
    (N : V → V → Prop) (sym : ∀ x y, N x y → N y x) (same : ∀ x y, g x = g y → N x y)
    (k : ℕ) {c : V → Fin n} (hc : c ∈ valid I e g N k) :
    ((valid I e g N k).filter (fun b => orient N b = orient N c)) =
    paint I (orient N c) := by
  obtain ⟨_,_,pr,so,inv⟩ := mem_filter.mp hc
  ext b
  rw [mem_filter,inside_paint]
  constructor
  · rintro ⟨hb,h⟩
    rw [← h]
    exact ⟨(mem_filter.mp hb).2.1,fun _ _ h => h.2⟩
  rintro ⟨pal,ord⟩
  have lt (x y : V) (h : N x y) : b x < b y ↔ c x < c y := by
    refine ⟨fun l => ?_,fun l => ord x y ⟨h,l⟩⟩
    have ne := pr x y ⟨fun e => l.ne (congrArg b e),h⟩
    exact lt_of_not_ge (fun ge => l.asymm (ord y x ⟨sym x y h,lt_of_le_of_ne ge ne.symm⟩))
  refine ⟨mem_filter.mpr ⟨mem_univ _,pal,fun x y h => ?_,fun x y h h' => ?_,?_⟩,?_⟩
  · rcases (pr x y h).lt_or_gt with l|l
    · exact ((lt x y h.2).mpr l).ne
    exact ((lt y x (sym x y h.2)).mpr l).ne'
  · exact (lt x y (same x y h')).mpr (so x y h h')
  · rw [← inv]
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro y _
    by_cases h : N x y
    · simp only [lt y x (sym x y h)]
    simp [h]
  · funext x y
    by_cases h : N x y
    · simp [orient,h,lt x y h]
    simp [orient,h]

lemma graph_weight (I : Finset (Fin n)) (e : V ↪ Fin n) (g : V → Fin n)
    (N : V → V → Prop) (sym : ∀ x y, N x y → N y x) (same : ∀ x y, g x = g y → N x y)
    (k a m : ℕ) (u v : Fin n) (hu : u ∈ I) (hv : v ∈ I)
    (hu' : rank I u = 0) (hv' : rank I v = m+1) :
    ∑ c ∈ valid I e g N k, issue I a m u v (content c) =
    ∑ R ∈ (valid I e g N k).image (orient N), marked R a m := by
  rw [← sum_fiberwise_of_maps_to (g:=orient N) (t:=(valid I e g N k).image (orient N))
    (fun c h => mem_image_of_mem _ h)]
  apply sum_congr rfl
  intro R hR
  obtain ⟨c,hc,rfl⟩ := mem_image.mp hR
  rw [fiber I e g N sym same k hc,weighted I _ a m u v hu hv hu' hv']

end Ends
end

open Finset TerminalRows
open scoped Classical
noncomputable section
namespace Ends
variable {n : ℕ} {I : Finset (Fin n)} {z : P n}
abbrev Cell (I : Finset (Fin n)) (z : P n) :=
  {p : Fin n × Fin n // p.2 ∈ I ∧ p.1.val < z p.2}
def index (x : Cell I z) := x.val.1
def col (x : Cell I z) := x.val.2
def chain (I : Finset (Fin n)) (z : P n) (x y : Cell I z) : Prop :=
  index x = index y ∧ col x < col y

lemma cell_ext {x y : Cell I z} (hi : index x = index y) (hc : col x = col y) :
    x = y := Subtype.ext (Prod.ext hi hc)

lemma cell_band (I : Finset (Fin n)) (z : P n) (r : Fin n) :
    bands (index (I:=I) (z:=z)) col r = I.filter (fun i => r.val < z i) := by
  ext i
  rw [origin,mem_filter]
  constructor
  · rintro ⟨x,rfl,rfl⟩
    exact x.2
  exact fun h => ⟨⟨(r,i),h⟩,rfl,rfl⟩

lemma cell_col (I : Finset (Fin n)) (z : P n) (i : Fin n) :
    content (col (I:=I) (z:=z)) i = if i ∈ I then #(univ.filter fun r : Fin n =>
        r.val < z i) else 0 := by
  rw [← total_content (r:=index) (fun _ _ => cell_ext),total_eval]
  simp_rw [cell_band,mem_filter]
  by_cases h : i ∈ I <;> simp [h]

lemma column_size {N : ℕ} (hN : N ≤ n) (hz : domain I N z) :
    content (col (I:=I) (z:=z)) = z := by
  ext i
  rw [cell_col]
  by_cases h : i ∈ I
  · rw [if_pos h]
    apply OMA.R_arxiv_2509_02841_c2_R2.initial_card
    apply le_trans _ hN
    rw [← hz.2.2]
    exact single_le_sum (f:=fun i => z i) (fun _ _ => Nat.zero_le _) h
  rw [if_neg h,hz.1 i h]

lemma cell_card {N : ℕ} (hN : N ≤ n) (hz : domain I N z) :
    Fintype.card (Cell I z) = N := by
  conv_rhs => rw [← hz.2.2]
  have h := column_size hN hz
  have ec : ∑ i ∈ I, content (col (I:=I) (z:=z)) i = ∑ i ∈ I, z i := by rw [h]
  rw [← ec]
  simp_rw [eval_count,card_filter]
  rw [sum_comm]
  have h1 (x : Cell I z) : (∑ i ∈ I, if col x = i then 1 else 0) = (1:ℕ) := by
    rw [sum_ite_eq, if_pos (show col x ∈ I from x.2.1)]
  simp_rw [h1]
  simp

lemma cell_mono (I : Finset (Fin n)) (z : P n) :
    ∀ x y, chain I z x y → (col x).val < (col y).val := fun _ _ h => h.2

lemma unique_paint {c : Cell I z → Fin n} (hc : c ∈ paint I (chain I z)) :
    unique index c := by
  intro x y he eq
  have lt := (inside_paint.mp hc).2
  rcases lt_trichotomy (col x) (col y) with l|l|l
  · exact False.elim ((lt x y ⟨he,l⟩).ne eq)
  · exact cell_ext he l
  exact False.elim ((lt y x ⟨he.symm,l⟩).ne eq.symm)

lemma cell_perm {c : Cell I z → Fin n} (hc : c ∈ paint I (chain I z)) :
    perm index c = perm index (col (I:=I) (z:=z)) := by
  funext x
  have h (y : Cell I z) (hy : index y = index x) : c y < c x ↔ col y < col x := by
    refine ⟨fun l => ?_, fun l => (inside_paint.mp hc).2 y x ⟨hy,l⟩⟩
    rcases lt_trichotomy (col y) (col x) with a|a|a
    · exact a
    · exact False.elim (l.ne (congrArg c (cell_ext hy a)))
    exact False.elim (l.asymm ((inside_paint.mp hc).2 x y ⟨hy.symm,a⟩))
  let s := (row (index (I:=I) (z:=z)) (index x)).filter (fun y => col y < col x)
  have he (f : Cell I z → Fin n) (hf : unique index f)
      (hord : ∀ y, index y = index x → (f y < f x ↔ col y < col x)) :
      perm index f x = #s := by
    have e : (bands index f (index x)).filter (· < f x) = s.image f := by
      ext i
      rw [mem_filter,origin,mem_image]
      constructor
      · rintro ⟨⟨y,hy,rfl⟩,hl⟩
        exact ⟨y,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hy⟩,(hord y hy).mp hl⟩,rfl⟩
      rintro ⟨y,hy,rfl⟩
      obtain ⟨hh,l⟩ := mem_filter.mp hy
      have hyx := (mem_filter.mp hh).2
      exact ⟨⟨y,hyx,rfl⟩,(hord y hyx).mpr l⟩
    unfold perm rank
    rw [e,card_image_iff.mpr]
    exact (distinct hf _).mono (filter_subset _ _)
  rw [he c (unique_paint hc) h,he col (fun _ _ => cell_ext) (fun _ _ => Iff.rfl)]

lemma chain_count (I : Finset (Fin n)) (z d : P n) :
    #((paint I (chain I z)).filter fun c => content c = d) = entry I d z := by
  let r := index (I:=I) (z:=z)
  have uq : unique r col := fun _ _ => cell_ext
  have size (i : Fin n) : #(row r i) = #(I.filter fun j => i.val < z j) := by
    rw [← nband uq,cell_band]
  unfold entry
  apply card_bij (fun c _ => bands r c)
  · intro c hc
    obtain ⟨hc,he⟩ := mem_filter.mp hc
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,(total_content (r:=r)
      (unique_paint hc)).trans he⟩
    intro i
    refine ⟨?_,(nband (r:=r) (unique_paint hc) i).trans (size i)⟩
    intro j hj
    obtain ⟨x,_,rfl⟩ := origin.mp hj
    exact (inside_paint.mp hc).1 x
  · intro c hc b hb eq
    exact recover ((cell_perm (mem_filter.mp hc).1).trans
      (cell_perm (mem_filter.mp hb).1).symm) eq
  intro f hf
  obtain ⟨hf,he⟩ := mem_filter.mp hf
  have hs := (mem_filter.mp hf).2
  obtain ⟨c,hc,per⟩ := recolour (f:=f) uq (fun i => (hs i).2.trans (size i).symm)
  have hp : c ∈ paint I (chain I z) := by
    refine inside_paint.mpr ⟨fun x => ?_,fun x y h => ?_⟩
    · have h := inside r c x
      rw [hc] at h
      exact (hs _).1 h
    · apply (perm_lt (r:=r) h.1).mp
      rw [per]
      exact (perm_lt (r:=r) h.1).mpr h.2
  refine ⟨c,mem_filter.mpr ⟨hp,?_⟩,hc⟩
  rw [← total_content (r:=r) (unique_paint hp),hc,he]

end Ends
end

open Finset TerminalRows
open scoped Classical
noncomputable section
namespace Ends
variable {n : ℕ} {V : Type} [Fintype V] {I : Finset (Fin n)}

def ordinary (S : Finset (V → Fin n)) (I : Finset (Fin n))
    (F : Finset (P n)) (h : P n → ℕ) : Prop :=
  ∀ d : P n, #(S.filter fun c => content c = d) = ∑ z ∈ F, entry I d z * h z

lemma evaluate_hist {S : Finset (V → Fin n)} {F : Finset (P n)} {h : P n → ℕ}
    (ho : ordinary S I F h) (w : P n → ℤ) :
    ∑ c ∈ S, w (content c) = ∑ z ∈ F, (h z : ℤ) *
      ∑ b ∈ paint I (chain I z), w (content b) := by
  let T := S.image content ∪ (F.biUnion (fun z => (paint I (chain I z)).image content))
  have sw {X : Type} [Fintype X] (U : Finset (X → Fin n)) (hs : U.image content ⊆ T) :
      ∑ c ∈ U, w (content c) =
        ∑ d ∈ T, (#(U.filter fun c => content c = d) : ℤ) * w d := by
    have le : ∀ c ∈ U, content c ∈ T := fun _ hc => hs (mem_image_of_mem _ hc)
    rw [← sum_fiberwise_of_maps_to le]
    apply sum_congr rfl
    intro d _
    have eq : ∀ c ∈ U.filter (fun c => content c = d), w (content c) = w d :=
      fun c hc => congrArg w (mem_filter.mp hc).2
    rw [sum_congr rfl eq,sum_const,nsmul_eq_mul]
  rw [sw S subset_union_left]
  trans ∑ z ∈ F, ∑ d ∈ T, (h z:ℤ) * ((entry I d z:ℤ) * w d)
  · rw [sum_comm (s:=F)]
    apply sum_congr rfl
    intro d _
    rw [ho d, Nat.cast_sum,sum_mul]
    apply sum_congr rfl
    intro z _
    rw [Nat.cast_mul]
    ring
  apply sum_congr rfl
  intro z hz
  have sub : (paint I (chain I z)).image content ⊆ T :=
    fun d hd => mem_union_right _ (mem_biUnion.mpr ⟨z,hz,hd⟩)
  rw [sw _ sub,mul_sum]
  simp_rw [chain_count]

def oriented (S : Finset (V → Fin n)) (N : V → V → Prop) := S.image (orient N)

lemma eval_marked (I : Finset (Fin n)) (e : V ↪ Fin n) (g : V → Fin n)
    (N : V → V → Prop) (sym : ∀ x y, N x y → N y x) (same : ∀ x y, g x = g y → N x y)
    (k a m : ℕ) (hm : m+2 ≤ #I) {F : Finset (P n)} {h : P n → ℕ}
    (ho : ordinary (valid I e g N k) I F h) :
    ∑ R ∈ oriented (valid I e g N k) N, marked R a m =
      ∑ z ∈ F, (h z : ℤ) * marked (chain I z) a m := by
  obtain ⟨u,hu,hu'⟩ := at_rank I (show 0 < #I by omega)
  obtain ⟨v,hv,hv'⟩ := at_rank I (show m+1 < #I by omega)
  unfold oriented
  rw [← graph_weight I e g N sym same k a m u v hu hv hu' hv',evaluate_hist ho]
  apply sum_congr rfl
  intro z _
  rw [weighted I _ a m u v hu hv hu' hv']

theorem moments (I : Finset (Fin n)) (e : V ↪ Fin n) (g : V → Fin n)
    (N : V → V → Prop) (sym : ∀ x y, N x y → N y x) (same : ∀ x y, g x = g y → N x y)
    (k a : ℕ) (ha : a < Fintype.card V) (hs : Fintype.card V - a + 1 ≤ #I)
    {F : Finset (P n)} {h : P n → ℕ} (hF : ∀ z ∈ F, domain I (Fintype.card V) z)
    (ho : ordinary (valid I e g N k) I F h) :
    ∑ R ∈ oriented (valid I e g N k) N, markedCount R a =
      ∑ z ∈ F, h z * markedCount (chain I z) a := by
  let D := oriented (valid I e g N k) N
  let t := Fintype.card V-a-1
  let l := -( (-1 : ℤ)^(Fintype.card V-a))
  have eq : test t (∑ R ∈ D, marked R a) =
      test t (∑ z ∈ F, (h z : ℤ) • marked (chain I z) a) := by
    apply test_eq
    intro m hm
    simp only [Finset.sum_apply,zsmul_eq_mul]
    exact eval_marked I e g N sym same k a m (by unfold t at hm; omega) ho
  have bound : Fintype.card V ≤ n := by simpa using Fintype.card_le_of_injective e e.injective
  apply (Nat.cast_injective (R:=ℤ))
  apply mul_left_cancel₀ (show l ≠ 0 by unfold l; exact neg_ne_zero.mpr (pow_ne_zero _ (by decide)))
  rw [Nat.cast_sum,Nat.cast_sum,mul_sum,mul_sum]
  rw [map_sum,map_sum] at eq
  refine Eq.trans ?_ (eq.trans ?_)
  · apply sum_congr rfl
    intro R hR
    obtain ⟨c,_,rfl⟩ := mem_image.mp hR
    exact (marked_test _ _ (mono_orient N c) a).symm
  apply sum_congr rfl
  intro z hz
  have hcell := cell_card bound (hF z hz)
  have he := marked_test _ _ (cell_mono I z) a
  rw [hcell] at he
  rw [map_smul,zsmul_eq_mul,Int.cast_id,Nat.cast_mul]
  unfold t l
  rw [he]
  ring


end Ends
end

open Finset
open scoped Classical
noncomputable section
namespace Ends
variable {V : Type} [Fintype V] {R : V → V → Prop}

/-- Only non-isolated sources may be distinguished. -/
abbrev start (R : V → V → Prop) := (low R \ up R).Nonempty

def restricted (R : V → V → Prop) (u : V) (a : ℕ) :=
  ((powersetCard a (low R)).filter fun A => #(up R \ A) = 1).filter (fun A => u ∉ A)
def mass (R : V → V → Prop) (a : ℕ) :=
  if h : start R then #(restricted R h.choose a) else 0

lemma mark_mem {a : ℕ} {u : V} {A : Finset V} :
    A ∈ restricted R u a ↔ (A ⊆ low R ∧ #A = a) ∧ #(up R \ A) = 1 ∧ u ∉ A := by
  simp [restricted,mem_powersetCard,and_assoc]

lemma start_of_arc (rank : V → ℕ) (h : ∀ x y, R x y → rank x < rank y)
    {x y : V} (ar : R x y) : start R := by
  let S := univ.filter (fun v => ∃ w, R v w)
  obtain ⟨u,hu,le⟩ := exists_min_image S rank ⟨x,mem_filter.mpr ⟨mem_univ _,y,ar⟩⟩
  obtain ⟨w,ew⟩ := (mem_filter.mp hu).2
  refine ⟨u,mem_sdiff.mpr ⟨in_low.mpr (fun z hz => ?_), fun hs => in_up.mp hs w ew⟩⟩
  exact (le z (mem_filter.mpr ⟨mem_univ _,u,hz⟩)).not_gt (h z u hz)

lemma mass_succ (hs : start R) (a : ℕ) :
    markedCount R (a+1) = mass R (a+1) + mass R a := by
  let u := hs.choose
  obtain ⟨hu,hn⟩ := mem_sdiff.mp hs.choose_spec
  have up_eq (A : Finset V) : up R \ insert u A = up R \ A := by
    ext x
    by_cases h : x = u
    · subst x
      simp [u,hn]
    simp [h]
  let M := (powersetCard (a+1) (low R)).filter fun A => #(up R \ A) = 1
  unfold mass
  simp only [dif_pos hs]
  change #M = #(M.filter fun A => u ∉ A) + #(restricted R u a)
  have cut := card_filter_add_card_filter_not (s:=M) (fun A => u ∈ A)
  rw [← cut,add_comm]
  congr 1
  symm
  refine card_bij' (fun A _ => insert u A) (fun A _ => A.erase u) ?_ ?_ ?_ ?_
  · intro A hA
    obtain ⟨⟨sub,sz⟩,high,h⟩ := mark_mem.mp hA
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨insert_subset_iff.mpr ⟨hu,sub⟩,by rw [card_insert_of_notMem h,sz]⟩,
      by rw [up_eq,high]⟩,mem_insert_self _ _⟩
  · intro A hA
    obtain ⟨hm,h⟩ := mem_filter.mp hA
    obtain ⟨hp,high⟩ := mem_filter.mp hm
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp hp
    apply mark_mem.mpr
    refine ⟨⟨(erase_subset _ _).trans sub,by rw [card_erase_of_mem h,sz,Nat.add_sub_cancel]⟩,
      ?_,notMem_erase _ _⟩
    rw [← up_eq,insert_erase h,high]
  · intro A hA
    exact erase_insert (mark_mem.mp hA).2.2
  · intro A hA
    exact insert_erase (mem_filter.mp hA).2

lemma mass_top (hs : start R) (a : ℕ) (ha : Fintype.card V ≤ a + 1) :
    mass R a = 0 := by
  rw [mass,dif_pos hs,card_eq_zero]
  apply eq_empty_of_forall_notMem
  intro A hA
  obtain ⟨⟨sub,sz⟩,high,h⟩ := mark_mem.mp hA
  obtain ⟨x,hx⟩ := card_pos.mp (high ▸ (show 0 < (1:ℕ) by decide) : 0 < #(up R \ A))
  obtain ⟨top,notin⟩ := mem_sdiff.mp hx
  have ne : x ≠ hs.choose := fun e => (mem_sdiff.mp hs.choose_spec).2 (e ▸ top)
  have le := card_le_univ (insert x (insert hs.choose A))
  rw [card_insert_of_notMem (by simp [ne,notin]),card_insert_of_notMem h,sz] at le
  omega

lemma up_erase {u : V} (hu : u ∉ up R) :
    up R \ (low R).erase u = up R \ low R := by
  ext x
  by_cases h : x = u
  · subst x
    simp [hu]
  simp [h]

lemma mass_ge (hs : start R) (a : ℕ) (hsize : #(low R) = a+1)
    (ht : #(up R \ low R) = 1) : 1 ≤ mass R a := by
  rw [mass,dif_pos hs]
  apply card_pos.mpr
  obtain ⟨hl,hu⟩ := mem_sdiff.mp hs.choose_spec
  exact ⟨_,mark_mem.mpr ⟨⟨erase_subset hs.choose (low R),by rw [card_erase_of_mem hl,hsize,Nat.add_sub_cancel]⟩,
    by rw [up_erase hu,ht],notMem_erase _ _⟩⟩

lemma mass_sink {a : ℕ} (h : 0 < mass R a) : #(up R \ low R) ≤ 1 := by
  unfold mass at h
  split at h
  · obtain ⟨A,hA⟩ := card_pos.mp h
    obtain ⟨⟨sub,_⟩,high,_⟩ := mark_mem.mp hA
    rw [← high]
    exact card_le_card (sdiff_subset_sdiff (Subset.refl _) sub)
  exact (lt_irrefl _ h).elim

lemma mass_single (hl : #(low R \ up R) = 1) (ht : #(up R \ low R) = 1)
    (a : ℕ) : mass R a = if #(low R) = a+1 then 1 else 0 := by
  have hs : start R := card_pos.mp (by omega)
  let u := hs.choose
  have hu : u ∈ low R \ up R := hs.choose_spec
  obtain ⟨le,nu⟩ := mem_sdiff.mp hu
  have eu : low R \ up R = {u} :=
    eq_of_subset_of_card_le (singleton_subset_iff.mpr hu) (by simp [hl]) |>.symm
  have uniq (A : Finset V) (hA : A ∈ restricted R u a) :
      A = (low R).erase u ∧ #(low R) = a+1 := by
    obtain ⟨⟨sub,sz⟩,high,h⟩ := mark_mem.mp hA
    have e : up R \ low R = up R \ A := eq_of_subset_of_card_le
      (sdiff_subset_sdiff (Subset.refl _) sub) (by omega)
    have ea : A = (low R).erase u := by
      ext x
      rw [mem_erase]
      refine ⟨fun hx => ⟨fun ex => h (ex ▸ hx),sub hx⟩,fun hx => ?_⟩
      by_contra hn
      have n : x ∉ up R := by
        intro hh
        have h1 : x ∈ up R \ A := mem_sdiff.mpr ⟨hh,hn⟩
        rw [← e] at h1
        exact (mem_sdiff.mp h1).2 hx.2
      have h1 : x ∈ low R \ up R := mem_sdiff.mpr ⟨hx.2,n⟩
      rw [eu,mem_singleton] at h1
      exact hx.1 h1
    have ne := card_pos.mpr (show (low R).Nonempty from ⟨u,le⟩)
    rw [ea,card_erase_of_mem le] at sz
    exact ⟨ea,by omega⟩
  split
  · rename_i h
    apply le_antisymm _ (mass_ge hs a h ht)
    rw [mass,dif_pos hs]
    exact card_le_one.mpr (fun x hx y hy => (uniq x hx).1.trans (uniq y hy).1.symm)
  · rename_i h
    rw [mass,dif_pos hs,card_eq_zero]
    exact eq_empty_of_forall_notMem fun A ha => h (uniq A ha).2

end Ends
end

open Finset TerminalRows
open scoped Classical
noncomputable section
namespace Ends
variable {n : ℕ} {V : Type} [Fintype V] {I : Finset (Fin n)} {F : Finset (P n)}
    {N : V → V → Prop} {S : Finset (V → Fin n)} {h : P n → ℕ}

lemma descend (D : Finset (V → V → Prop)) (s : ℕ) (hs : s < Fintype.card V)
    (bound : Fintype.card V ≤ n) (hF : ∀ z ∈ F, domain I (Fintype.card V) z)
    (hD : ∀ R ∈ D, start R)
    (hz : ∀ z ∈ F, 0 < h z → start (chain I z))
    (hm : ∀ a, s < a → a < Fintype.card V →
      ∑ R ∈ D, markedCount R a = ∑ z ∈ F, h z * markedCount (chain I z) a) :
    ∑ R ∈ D, mass R s = ∑ z ∈ F, h z * mass (chain I z) s := by
  have le : s ≤ Fintype.card V - 1 := by omega
  induction le using Nat.decreasingInduction with
  | self =>
    rw [sum_eq_zero, sum_eq_zero]
    · intro z hz'
      by_cases good : 0 < h z
      · rw [mass_top (hz z hz' good) _ (by rw [cell_card bound (hF _ hz')]; omega),mul_zero]
      rw [Nat.eq_zero_of_not_pos good,zero_mul]
    intro R hR
    exact mass_top (hD R hR) _ (by omega)
  | of_succ j hj ih =>
    have e := hm (j+1) (by omega) (by omega)
    have ih' := ih (by omega) (fun a ha => hm a (by omega))
    have lhs (R) (hr : R ∈ D) := mass_succ (hD R hr) j
    have rhs (z) (hr : z ∈ F) : h z * markedCount (chain I z) (j+1) =
        h z * mass (chain I z) (j+1) + h z * mass (chain I z) j := by
      by_cases pos : 0 < h z
      · rw [mass_succ (hz z hr pos),Nat.mul_add]
      simp [Nat.eq_zero_of_not_pos pos]
    rw [sum_congr rfl lhs,sum_congr rfl rhs,sum_add_distrib,sum_add_distrib,ih'] at e
    exact Nat.add_left_cancel e

end Ends
end

open Finset TerminalRows
open scoped Classical
noncomputable section
namespace Ends
variable {n : ℕ} {I : Finset (Fin n)} {z d : P n} {u : Fin n} {t : ℕ}

local instance (priority := high) cellEq (I : Finset (Fin n)) (z : P n) : DecidableEq (Cell I z) := fun x y => Classical.propDecidable (x = y)

def first (I : Finset (Fin n)) (u : Fin n) : Prop := u ∈ I ∧ ∀ i ∈ I, u ≤ i
def slender (u : Fin n) (z : P n) : Prop := ∀ i, i ≠ u → z i ≤ 1

lemma chain_low (hu : first I u) (hz : domain I t z) (x : Cell I z) :
    x ∈ low (chain I z) ↔ col x = u := by
  rw [in_low]
  constructor
  · intro h
    have le := hu.2 (col x) x.2.1
    have sub : (index x).val < z u := x.2.2.trans_le (hz.2.1 hu.1 x.2.1 le)
    exact le.eq_or_lt.elim Eq.symm fun lt =>
      (h ⟨(index x,u),hu.1,sub⟩ ⟨rfl,lt⟩).elim
  intro e y hy
  exact (hu.2 _ y.2.1).not_gt (hy.2.trans_eq e)

lemma low_size (hu : first I u) (hz : domain I t z) (ht : t ≤ n) :
    #(low (chain I z)) = z u := by
  have eq := congrArg (fun p : P n => p u) (column_size ht hz)
  change content _ u = z u at eq
  rw [eval_count] at eq
  rw [← eq]
  congr 1
  ext x
  simp [chain_low hu hz]

lemma row_sink (hu : first I u) (hz : domain I t z) {i : Fin n} (hi : i ∈ I)
    (hne : i ≠ u) (r : Fin n) (hr : r.val < z i) :
    ∃ x ∈ up (chain I z) \ low (chain I z), index x = r := by
  let S := I.filter fun j => r.val < z j
  obtain ⟨j,hj,hmax⟩ := exists_max_image S id ⟨i,mem_filter.mpr ⟨hi,hr⟩⟩
  let x : Cell I z := ⟨(r,j),mem_filter.mp hj⟩
  have lt : u < j := lt_of_lt_of_le (lt_of_le_of_ne (hu.2 i hi) hne.symm)
    (hmax i (mem_filter.mpr ⟨hi,hr⟩))
  refine ⟨x,mem_sdiff.mpr ⟨in_up.mpr (fun y hy => ?_), fun h => lt.ne ((chain_low hu hz x).mp h).symm⟩,rfl⟩
  have sub : col y ∈ S := mem_filter.mpr ⟨y.2.1,by
    change (index x).val < z (col y)
    rw [hy.1]
    exact y.2.2⟩
  exact (show col y ≤ j from hmax _ sub).not_gt hy.2

lemma two_high (hu : first I u) (hz : domain I t z) (ht : t ≤ n)
    (bad : ¬slender u z) : 1 < #(up (chain I z) \ low (chain I z)) := by
  unfold slender at bad
  push Not at bad
  obtain ⟨i,ne,lt⟩ := bad
  have hi : i ∈ I := by
    by_contra hn
    rw [hz.1 i hn] at lt
    omega
  have v : z i ≤ n := by
    apply le_trans _ ht
    rw [← hz.2.2]
    exact single_le_sum (f:=fun i => z i) (fun _ _ => Nat.zero_le _) hi
  obtain ⟨x,hx,ex⟩ := row_sink hu hz hi ne ⟨0,by omega⟩ (by exact Nat.zero_lt_of_lt lt)
  obtain ⟨y,hy,ey⟩ := row_sink hu hz hi ne ⟨1,by omega⟩ lt
  exact one_lt_card.mpr ⟨x,hx,y,hy,fun eq => by
    have h := ex.symm.trans ((congrArg index eq).trans ey)
    exact Nat.zero_ne_one (congrArg Fin.val h)⟩

lemma one_row (hz : slender u z) {x y : Cell I z} (lt : chain I z x y) :
    (index x).val = 0 ∧ (index y).val = 0 := by
  have small (v : Cell I z) (h : col v ≠ u) : (index v).val = 0 := by
    have l := hz _ h
    have e : (index v).val < z (col v) := v.2.2
    omega
  rw [lt.1]
  by_cases h : col y = u
  · have eq := small x (fun e => lt.2.ne (e.trans h.symm))
    rw [lt.1] at eq
    exact ⟨eq,eq⟩
  exact ⟨small y h,small y h⟩

lemma chain_single (hu : first I u) (hz : domain I t z) (hm : slender u z)
    (hs : start (chain I z)) :
    #(low (chain I z) \ up (chain I z)) = 1 ∧ #(up (chain I z) \ low (chain I z)) = 1 := by
  have first_arc (v : Cell I z) (h : v ∉ up (chain I z)) : (index v).val = 0 := by
    rw [in_up] at h
    push Not at h
    obtain ⟨w,hw⟩ := h
    exact (one_row hm hw).1
  have last_arc (v : Cell I z) (h : v ∉ low (chain I z)) : (index v).val = 0 := by
    rw [in_low] at h
    push Not at h
    obtain ⟨w,hw⟩ := h
    exact (one_row hm hw).2
  obtain ⟨x,hx⟩ := hs
  obtain ⟨hl,hn⟩ := mem_sdiff.mp hx
  have he := hn
  rw [in_up] at he
  push Not at he
  obtain ⟨y,hy⟩ := he
  have ney : col y ≠ u := fun e => hy.2.ne (((chain_low hu hz x).mp hl).trans e.symm)
  obtain ⟨w,hw,_⟩ := row_sink hu hz (i:=col y) y.2.1 ney (index y) y.2.2
  constructor
  · apply Nat.le_antisymm _ (card_pos.mpr ⟨x,hx⟩)
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨la,ha'⟩ := mem_sdiff.mp ha
    obtain ⟨lb,hb'⟩ := mem_sdiff.mp hb
    exact cell_ext (Fin.ext ((first_arc a ha').trans (first_arc b hb').symm))
      (((chain_low hu hz a).mp la).trans ((chain_low hu hz b).mp lb).symm)
  · apply Nat.le_antisymm _ (card_pos.mpr ⟨w,hw⟩)
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨la,ha'⟩ := mem_sdiff.mp ha
    obtain ⟨lb,hb'⟩ := mem_sdiff.mp hb
    have e := Fin.ext ((last_arc a ha').trans (last_arc b hb').symm)
    exact cell_ext e (le_antisymm (le_of_not_gt (fun l => in_up.mp lb a ⟨e.symm,l⟩))
      (le_of_not_gt (fun l => in_up.mp la b ⟨e,l⟩)))

lemma slender_eq (hd : domain I t d) (hz : domain I t z) (md : slender u d)
    (mz : slender u z) (e : d u = z u) : d = z := by
  have main {d z : P n} (hd : domain I t d) (hz : domain I t z) (md : slender u d)
      (mz : slender u z) (e : d u = z u) (i : Fin n) : d i ≤ z i := by
    by_contra! h
    have ne : i ≠ u := fun eq => (eq ▸ h : z u < d u).ne e.symm
    have hi : i ∈ I := by
      by_contra hn
      rw [hd.1 i hn] at h
      omega
    have hle : ∀ j ∈ I, z j ≤ d j := by
      intro j hj
      by_cases hj' : j = u
      · exact le_of_eq (hj' ▸ e.symm)
      have hd' := md i ne
      have hz' := mz j hj'
      rcases le_total i j with l|l
      · exact (hz.2.1 hi hj l).trans (by omega)
      exact le_trans (by omega : z j ≤ d i) (hd.2.1 hj hi l)
    have hlt : ∑ j ∈ I, z j < ∑ j ∈ I, d j := sum_lt_sum hle ⟨i,hi,h⟩
    rw [hd.2.2,hz.2.2] at hlt
    exact hlt.false
  ext i
  exact le_antisymm (main hd hz md mz e i) (main hz hd mz md e.symm i)

lemma chain_mass (hu : first I u) (hz : domain I t z) (hd : domain I t d)
    (ht : t ≤ n) (md : slender u d) (hs : start (chain I z))
    (a : ℕ) (he : d u = a + 1) :
    mass (chain I z) a = if z = d then 1 else 0 := by
  by_cases hm : slender u z
  · obtain ⟨l,r⟩ := chain_single hu hz hm hs
    rw [mass_single l r,low_size hu hz ht]
    have iff : z u = a+1 ↔ z = d := ⟨fun h => slender_eq hz hd hm md (h.trans he.symm),
      fun e => e.symm ▸ he⟩
    simp only [iff]
  have hn : z ≠ d := fun h => hm (h.symm ▸ md)
  rw [if_neg hn]
  exact Nat.eq_zero_of_not_pos fun pos => (two_high hu hz ht hm).not_ge (mass_sink pos)

end Ends
end

open Finset TerminalRows
open scoped Classical
noncomputable section
namespace Ends
variable {n : ℕ} {V : Type} [Fintype V] {I : Finset (Fin n)} {F : Finset (P n)}
    {u : Fin n} {d z : P n} {t : ℕ} {S : Finset (V → Fin n)} {h : P n → ℕ}

lemma diag (ht : t ≤ n) (hz : domain I t z) : entry I z z = 1 := by
  have he := OMA.R_arxiv_2509_02841_c2_R2_H2_R1_H2_R1.triangular I t ht z z hz
  exact (he (le_refl _)).trans (if_pos rfl)

lemma profile_exists (ht : Fintype.card V ≤ n) (hF : ∀ z ∈ F, domain I (Fintype.card V) z)
    (ho : ordinary S I F h) (hd : d ∈ F) (hp : 0 < h d) :
    ∃ c ∈ S, content c = d := by
  have positive : 0 < #(S.filter fun c => content c = d) := by
    rw [ho]
    apply lt_of_lt_of_le _ (single_le_sum (f:=fun z => entry I d z * h z)
      (fun _ _ => Nat.zero_le _) hd)
    rwa [diag ht (hF _ hd),one_mul]
  obtain ⟨x,hx⟩ := card_pos.mp positive
  exact ⟨x,mem_filter.mp hx⟩

lemma narrow_bound (hu : first I u) (hd : domain I t d) (md : slender u d) :
    t - d u + 1 ≤ #I := by
  have e := hd.2.2
  rw [← sum_erase_add _ _ hu.1] at e
  have l : ∑ i ∈ I.erase u, d i ≤ ∑ _i ∈ I.erase u, (1:ℕ) :=
    sum_le_sum (fun i hi => md i (mem_erase.mp hi).1)
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,card_erase_of_mem hu.1] at l
  have := card_pos.mpr (show I.Nonempty from ⟨u,hu.1⟩)
  omega

lemma chain_start (hu : first I u) (hz : domain I t z) (ht : t ≤ n)
    (lt : z u < t) : start (chain I z) := by
  have sz := cell_card ht hz
  have l := low_size hu hz ht
  have neq : low (chain I z) ≠ univ := by
    intro he
    rw [he,card_univ,sz] at l
    omega
  obtain ⟨x,hx⟩ : ∃ x, x ∉ low (chain I z) := by
    by_contra! h
    exact neq (eq_univ_of_forall h)
  rw [in_low] at hx
  push Not at hx
  obtain ⟨y,hy⟩ := hx
  exact start_of_arc _ (cell_mono I z) hy

end Ends
end

open Finset TerminalRows
open scoped Classical
noncomputable section
namespace Ends
variable {n : ℕ} {V : Type} [Fintype V] {I : Finset (Fin n)} {F : Finset (P n)}
    {u : Fin n} {d : P n} {e : V ↪ Fin n} {g : V → Fin n} {k : ℕ}
    {N : V → V → Prop} {h : P n → ℕ}

lemma different {c : V → Fin n} (lt : content c u < Fintype.card V) :
    ∃ x, c x ≠ u := by
  by_contra! h
  simp [eval_count,h] at lt

lemma graph_start (sym : ∀ x y, N x y → N y x) (arc : ∃ x y, x ≠ y ∧ N x y)
    {c : V → Fin n} (hc : c ∈ valid I e g N k) : start (orient N c) := by
  obtain ⟨x,y,h⟩ := arc
  rcases ((mem_filter.mp hc).2.2.1 x y h).lt_or_gt with l|l
  · exact start_of_arc _ (mono_orient N c) (x:=x) (y:=y) ⟨h.2,l⟩
  exact start_of_arc _ (mono_orient N c) (x:=y) (y:=x) ⟨sym x y h.2,l⟩

/-- An elementary coefficient with just one row of length at least two
    is the number of specified subsets of sources, summed over orientations. -/
theorem hook_coordinate (hu : first I u) (sym : ∀ x y, N x y → N y x)
    (same : ∀ x y, g x = g y → N x y) (arc : ∃ x y, x ≠ y ∧ N x y)
    (hF : ∀ z ∈ F, domain I (Fintype.card V) z)
    (ho : ordinary (valid I e g N k) I F h) (hd : d ∈ F) (md : slender u d)
    (j : ℕ) (hj : d u = j+1) (lt : d u < Fintype.card V) :
    ∑ R ∈ oriented (valid I e g N k) N, mass R j = h d := by
  have bound : Fintype.card V ≤ n := by simpa using Fintype.card_le_of_injective e e.injective
  have starts (R) (hr : R ∈ oriented (valid I e g N k) N) : start R := by
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hr
    exact graph_start sym arc hc
  have st (z : P n) (hz : z ∈ F) (hp : 0 < h z) : start (chain I z) := by
    obtain ⟨c,hc,he⟩ := profile_exists bound hF ho hz hp
    apply chain_start hu (hF z hz) bound
    rw [← he,eval_count,← card_univ]
    apply card_lt_card
    refine ⟨filter_subset _ _,fun h => ?_⟩
    obtain ⟨x,y,ar⟩ := arc
    exact (mem_filter.mp hc).2.2.1 x y ar (((mem_filter.mp (h (mem_univ x))).2).trans
      (mem_filter.mp (h (mem_univ y))).2.symm)
  have moments' (a) (ha : j < a) (lt : a < Fintype.card V) :=
    moments I e g N sym same k a lt (by have := narrow_bound hu (hF _ hd) md; omega) hF ho
  rw [descend _ j (by omega) bound hF starts st moments']
  rw [sum_eq_single_of_mem d hd]
  · by_cases hp : 0 < h d
    · rw [chain_mass hu (hF _ hd) (hF _ hd) bound md (st d hd hp) j hj,if_pos rfl,mul_one]
    simp [Nat.eq_zero_of_not_pos hp]
  intro z hz hn
  by_cases hp : 0 < h z
  · rw [chain_mass hu (hF _ hz) (hF _ hd) bound md (st z hz hp) j hj,if_neg hn,mul_zero]
  simp [Nat.eq_zero_of_not_pos hp]


end Ends
end

open Finset TerminalRows Ends
open scoped Classical
theorem OMA.solution : OMA.R_arxiv_2509_02841_c2_R2_H2_R1_H2_R1_H2_R1.H2 := by
  intro n I V _ e g N sym same k S P C F hF B h ho arc u hu hu' d hd md pos lt low' high'
  have ss : Ends.first I u := ⟨hu,hu'⟩
  have ordinary' : ordinary (valid I e g N k) I F h := by
    intro w
    exact ho w
  have dom : ∀ z ∈ F, domain I (Fintype.card V) z := fun z hz => (hF z).mp hz
  let j := d u - 1
  have eq : d u = j+1 := by unfold j; omega
  rw [← hook_coordinate ss sym same arc dom ordinary' hd md j eq lt]
  let D := oriented (valid I e g N k) N
  let T := D.filter (fun R => #(low' R) = d u ∧ #(high' R \ low' R) = 1)
  change #T ≤ _
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f:=fun R => mass R j)
    (show T ⊆ D from filter_subset _ _) (fun _ _ _ => Nat.zero_le _))
  apply le_trans (le_of_eq (show #T = ∑ _ ∈ T, (1:ℕ) by simp))
  apply sum_le_sum
  intro R hr
  obtain ⟨hr,sz,t⟩ := mem_filter.mp hr
  obtain ⟨c,hc,rfl⟩ := mem_image.mp hr
  apply mass_ge (graph_start sym arc hc) j
  · have E (R : V → V → Prop) : low R = low' R := by ext; simp [in_low,low']
    rw [E,sz,eq]
  · have E (R : V → V → Prop) : low R = low' R := by ext; simp [in_low,low']
    have U (R : V → V → Prop) : up R = high' R := by ext; simp [in_up,high']
    rw [E,U]
    exact t
