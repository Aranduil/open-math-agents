import OMAReductions.R_extremal_square_free_four_letters_R2
import Mathlib

-- Credit: @Qwert-ly

/-!
A finite prefix certificate and a bounded window suffice for the distinct opening.
The counting unit throughout is a gap together with a letter. Each of three
period bands removes at most two such choices in each orientation.
-/

namespace OMA.R_extremal_square_free_four_letters_R2_H1_R2
open OMA.S_extremal_square_free_four_letters (SquareFree)

/-- A prefix of the normalized word certifies all cutoffs up to 512. -/
def H1 : Prop :=
  ∀ v : List (Fin 4), v.length = 32 → v.take 3 = [0, 1, 2] → SquareFree v →
    ∃ n b : ℕ, ∃ S : Finset (ℕ × Fin 4),
      n ≤ 32 ∧ 1 ≤ b ∧ b ≤ 11 ∧ 3*b ≤ n+1 ∧
      3 ≤ S.card ∧ 512 < b + (n+2-2*b) * 2^(S.card-3) ∧
      ∀ r ∈ S, r.1 ≤ b ∧
        SquareFree ((v.take n).take r.1 ++ r.2 :: (v.take n).drop r.1)

/-- A single scale with enough choices in every allowed local context. -/
def H2 : Prop :=
  ∃ K : ℕ, 1 ≤ K ∧ K ≤ 256 ∧
    ∀ v : List (Fin 4), SquareFree v → v.length ≤ 17*K-3 →
    ∀ a : ℕ, a ≤ 8*K-1 → a+K-1 ≤ v.length →
      4*K ≤ v.length-(a+K-1) → v.length-(a+K-1) ≤ 8*K-1 →
      ∃ S : Finset (ℕ × Fin 4), 12 ≤ S.card ∧
        ∀ r ∈ S, a ≤ r.1 ∧ r.1 < a+K ∧
          ∀ i l : ℕ, 1 ≤ l → l ≤ 4*K → i+2*l ≤ v.length+1 →
            ¬ ∀ t, t < l → (v.take r.1 ++ r.2 :: v.drop r.1)[i+t]? =
              (v.take r.1 ++ r.2 :: v.drop r.1)[i+l+t]?

open OMA.R_extremal_square_free_four_letters_R2 (ins_get sf_iff sq_iff)

private abbrev Word := List (Fin 4)
private abbrev Pair := ℕ × Fin 4
private def ins (w : Word) (r : Pair) := w.take r.1 ++ r.2 :: w.drop r.1

private def Safe (w : Word) (r : Pair) (L : ℕ) : Prop :=
  ∀ i l : ℕ, 1 ≤ l → l ≤ L → i+2*l ≤ w.length+1 →
    ¬ ∀ t, t < l → (ins w r)[i+t]? = (ins w r)[i+l+t]?

private def Two (w : Word) (B : ℕ) : Prop :=
  ∃ p q : Pair, p ≠ q ∧ p.1 ≤ B ∧ q.1 ≤ B ∧ Safe w p (2*B) ∧ Safe w q (2*B)

private structure Occ (w : Word) (i p : ℕ) : Prop where
  pos : 1 ≤ p
  bound : i+2*p ≤ w.length
  eq : ∀ t, t < p → w[i+t]? = w[i+p+t]?

variable {w v : Word} {r s : Pair} {i j p q b n L : ℕ}

private lemma ins_len (w : Word) (r : Pair) : (ins w r).length = w.length+1 := by
  simp [ins]
  omega

private lemma noOcc (hw : SquareFree w) (h : Occ w i p) : False :=
  hw i (Finset.mem_range.mpr (by have := h.bound; omega)) p
    (Finset.mem_Icc.mpr ⟨h.pos, by have := h.bound; omega⟩) h.bound ((sq_iff w i p).mpr h.eq)

private lemma free (h : ∀ i p, Occ w i p → False) : SquareFree w := by
  intro i _ p hp he e
  exact h i p ⟨(Finset.mem_Icc.mp hp).1, he, (sq_iff w i p).mp e⟩

private lemma failure (h : ¬ Safe w r L) : ∃ i p, p ≤ L ∧ Occ (ins w r) i p := by
  unfold Safe at h
  push Not at h
  obtain ⟨i,p,hp,hl,he,e⟩ := h
  exact ⟨i,p,hl,hp,by rw [ins_len]; exact he,e⟩

private lemma excludes (h : Safe w r L) (hl : p ≤ L) (ho : Occ (ins w r) i p) : False :=
  h i p ho.pos hl (by simpa only [ins_len] using ho.bound) ho.eq

private lemma through (hw : SquareFree w) (hr : r.1 ≤ w.length) (h : Occ (ins w r) i p) :
    i ≤ r.1 ∧ r.1 < i+2*p := by
  have he := h.bound
  rw [ins_len] at he
  constructor
  · by_contra! ht
    refine noOcc hw (i := i-1) (p := p) ⟨h.pos, by omega, ?_⟩
    intro t ht'
    have e := h.eq t ht'
    unfold ins at e
    rw [ins_get _ _ _ hr, ins_get _ _ _ hr, if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega)] at e
    rwa [show i+t-1 = i-1+t by omega, show i+p+t-1 = i-1+p+t by omega] at e
  · by_contra! ht
    refine noOcc hw (i := i) (p := p) ⟨h.pos, by omega, ?_⟩
    intro t ht'
    have e := h.eq t ht'
    unfold ins at e
    rwa [ins_get _ _ _ hr, ins_get _ _ _ hr, if_pos (by omega), if_pos (by omega)] at e

/-! The two matches left after removing a first-half insertion. -/

private structure Hit (w : Word) (r : Pair) (i p : ℕ) : Prop where
  start : i ≤ r.1
  stop : r.1+1 < i+p
  bound : i+2*p ≤ w.length+1
  left : ∀ k, i ≤ k → k < r.1 → w[k]? = w[k+(p-1)]?
  right : ∀ k, r.1 ≤ k → k+1 < i+p → w[k]? = w[k+p]?
  letter : some r.2 = w[r.1+p-1]?

private lemma hit_of (hw : SquareFree w) (hr : r.1 ≤ w.length)
    (h : Occ (ins w r) i p) (hp : 2 ≤ p) (hf : r.1 < i+p) : Hit w r i p := by
  have hi := (through hw hr h).1
  have he := h.bound
  rw [ins_len] at he
  have eqn (k : ℕ) (hk : i ≤ k) (hk' : k < i+p) :
      (if k < r.1 then w[k]? else if k = r.1 then some r.2 else w[k-1]?) = w[k+p-1]? := by
    have e := h.eq (k-i) (by omega)
    unfold ins at e
    rwa [show i+(k-i) = k by omega, show i+p+(k-i) = k+p by omega,
      ins_get _ _ _ hr, ins_get _ _ _ hr, if_neg (show ¬ k+p < r.1 by omega),
      if_neg (show k+p ≠ r.1 by omega)] at e
  have left (k : ℕ) (hk : i ≤ k) (hk' : k < r.1) : w[k]? = w[k+(p-1)]? := by
    simpa only [if_pos hk', show k+p-1 = k+(p-1) by omega] using eqn k hk (by omega)
  refine ⟨hi, ?_, he, left, ?_, ?_⟩
  · by_contra! ht
    exact (sf_iff w).mp hw i (p-1) (by omega) (by omega) fun k hk hk' => left k hk (by omega)
  · intro k hk hk'
    have e := eqn (k+1) (by omega) hk'
    rwa [if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel,
      show k+1+p-1 = k+p by omega] at e
  · simpa using eqn r.1 hi hf

-- Two copies of the same segment with different shifts give a square
-- as soon as the segment is as long as the difference of the shifts.
private lemma overlap (hw : SquareFree w) {u z a : ℕ} (hlt : u < z)
    (he : a+(z-u)+z ≤ w.length)
    (h : ∀ k, a ≤ k → k < a+(z-u) → w[k+u]? = w[k+z]?) : False := by
  apply (sf_iff w).mp hw (a+u) (z-u) (by omega) (by omega)
  intro k hk hk'
  have e := h (k-u) (by omega) (by omega)
  rwa [show k-u+u = k by omega, show k-u+z = k+(z-u) by omega] at e

private lemma shifts (hw : SquareFree w) {u z a D : ℕ}
    (hu : a+D+u ≤ w.length) (hz : a+D+z ≤ w.length)
    (h₁ : u ≤ z+D) (h₂ : z ≤ u+D)
    (h : ∀ k, a ≤ k → k < a+D → w[k+u]? = w[k+z]?) : u = z := by
  rcases lt_trichotomy u z with hl | hl | hl
  · exact False.elim (overlap hw hl (a := a) (by omega) fun k hk hk' => h k hk (by omega))
  · exact hl
  · exact False.elim (overlap hw hl (a := a) (by omega) fun k hk hk' => (h k hk (by omega)).symm)

private lemma equal_period (hw : SquareFree w) (hr : Hit w r i p) (hs : Hit w s j p)
    (hne : r ≠ s) (hle : r.1 ≤ s.1) : i+p ≤ s.1 ∧ r.1 < j := by
  have hi := hr.start
  have hj := hs.start
  have hx := hr.stop
  have he := hs.bound
  have lt : r.1 < s.1 := by
    by_contra! h
    have e : r.1 = s.1 := by omega
    have c := hr.letter
    rw [e, ← hs.letter] at c
    exact hne (Prod.ext e (Option.some.inj c))
  have clash (k : ℕ) (a : r.1 ≤ k) (b' : k+1 < i+p) (c : j ≤ k) (d : k < s.1) :
      False := by
    have hn := hr.bound
    have e := (hs.left k c d).symm.trans (hr.right k a b')
    apply noOcc hw (i := k+(p-1)) (p := 1) ⟨le_rfl, by omega, ?_⟩
    intro t ht
    simpa only [show t = 0 by omega, Nat.add_zero, show k+(p-1)+1 = k+p by omega] using e
  constructor
  · by_contra! h
    by_cases h' : j < s.1
    · exact clash (s.1-1) (by omega) (by omega) (by omega) (by omega)
    apply (sf_iff w).mp hw (s.1-1) p (by omega) (by omega)
    intro k hk hk'
    rcases lt_or_ge k s.1 with hlt | hge
    · exact hr.right k (by omega) (by omega)
    · exact hs.right k hge (by omega)
  · by_contra! h
    exact clash r.1 le_rfl hx h lt

private lemma constraints (hw : SquareFree w) (hr : Hit w r i p) (hs : Hit w s j q)
    (hne : r ≠ s) (hle : r.1 ≤ s.1) {P D : ℕ}
    (hp : P < p) (hp' : p ≤ P+D) (hq : P < q) (hq' : q ≤ P+D) :
    (i+p ≤ s.1+D ∨ j+q ≤ s.1+D) ∧ (r.1 < i+D ∨ r.1 < j+D) := by
  by_cases e : p = q
  · subst q
    obtain ⟨h,k⟩ := equal_period hw hr hs hne hle
    exact ⟨.inl (by omega), .inr (by omega)⟩
  have hi := hr.bound
  have hj := hs.bound
  constructor
  · by_contra! h
    apply e
    apply shifts hw (a := s.1) (D := D) (by omega) (by omega) (by omega) (by omega)
    intro k hk hk'
    exact (hr.right k (by omega) (by omega)).symm.trans (hs.right k hk (by omega))
  · by_contra! h
    have xr := hr.stop
    have xs := hs.stop
    have e' : p-1 = q-1 := by
      apply shifts hw (a := r.1-D) (D := D) (by omega) (by omega) (by omega) (by omega)
      intro k hk hk'
      exact (hr.left k (by omega) (by omega)).symm.trans (hs.left k (by omega) (by omega))
    omega

private def Band (w : Word) (P D : ℕ) (r : Pair) : Prop :=
  ∃ i p, P < p ∧ p ≤ P+D ∧ Hit w r i p

private lemma no_three (hw : SquareFree w) {P D : ℕ} {t : Pair}
    (hr : Band w P D r) (hs : Band w P D s) (ht : Band w P D t)
    (e : r ≠ s) (f : r ≠ t) (g : s ≠ t)
    (a : r.1 ≤ s.1) (b' : s.1 ≤ t.1) (span : t.1+2*D ≤ r.1+P) : False := by
  obtain ⟨i,p,hp,hp',u⟩ := hr
  obtain ⟨j,q,hq,hq',v⟩ := hs
  obtain ⟨k,l,hl,hl',z⟩ := ht
  obtain ⟨x,y⟩ := constraints hw u v e a hp hp' hq hq'
  obtain ⟨x',y'⟩ := constraints hw v z g b' hq hq' hl hl'
  obtain ⟨x'',y''⟩ := constraints hw u z f (a.trans b') hp hp' hl hl'
  omega

private lemma pack (hw : SquareFree w) {P D : ℕ} (S : Finset Pair)
    (mem : ∀ r ∈ S, Band w P D r)
    (span : ∀ r ∈ S, ∀ s ∈ S, s.1+2*D ≤ r.1+P) : S.card ≤ 2 := by
  by_contra! h
  obtain ⟨r,hr,low⟩ := S.exists_min_image Prod.fst (Finset.card_pos.mp (by omega))
  have := Finset.card_erase_add_one hr
  obtain ⟨s,hs,t,ht,e⟩ := Finset.one_lt_card.mp (show 1 < (S.erase r).card by omega)
  obtain ⟨es,ms⟩ := Finset.mem_erase.mp hs
  obtain ⟨et,mt⟩ := Finset.mem_erase.mp ht
  rcases le_total s.1 t.1 with a | a
  · exact no_three hw (mem r hr) (mem s ms) (mem t mt) es.symm et.symm e
      (low s ms) a (span r hr t mt)
  · exact no_three hw (mem r hr) (mem t mt) (mem s ms) et.symm es.symm e.symm
      (low t mt) a (span r hr s ms)

private lemma reverse_occ (h : Occ w i p) : Occ w.reverse (w.length-(i+2*p)) p := by
  have he := h.bound
  refine ⟨h.pos, by rw [List.length_reverse]; omega, ?_⟩
  intro t ht
  rw [List.getElem?_reverse (by omega), List.getElem?_reverse (by omega),
    show w.length-1-(w.length-(i+2*p)+t) = i+p+(p-1-t) by omega,
    show w.length-1-(w.length-(i+2*p)+p+t) = i+(p-1-t) by omega]
  exact (h.eq _ (by omega)).symm

private lemma reverse_free (hw : SquareFree w) : SquareFree w.reverse := by
  apply free
  intro i p h
  have e := reverse_occ h
  rw [List.reverse_reverse] at e
  exact noOcc hw e

private def flipGap (w : Word) (r : Pair) : Pair := (w.length-r.1, r.2)

private lemma orient (hw : SquareFree w) (hr : r.1 ≤ w.length) {P D : ℕ}
    (hP : 1 ≤ P) (hp : P < p) (hp' : p ≤ P+D) (h : Occ (ins w r) i p) :
    Band w P D r ∨ Band w.reverse P D (flipGap w r) := by
  by_cases hf : r.1 < i+p
  · exact .inl ⟨i,p,hp,hp',hit_of hw hr h (by omega) hf⟩
  have e := reverse_occ h
  have he := h.bound
  rw [ins_len] at he
  have rev : (ins w r).reverse = ins w.reverse (flipGap w r) := by
    simp [ins, flipGap, List.reverse_take, List.reverse_drop]
  rw [ins_len, rev] at e
  exact .inr ⟨_,p,hp,hp',hit_of (reverse_free hw)
    (by simp [flipGap]) e (by omega) (by simp only [flipGap]; omega)⟩

private def Block (w : Word) (a k : ℕ) (r : Pair) : Prop :=
  a ≤ r.1 ∧ r.1 < a+k ∧ r.1 ≤ w.length

private def Loss (w : Word) (a k P D : ℕ) (r : Pair) : Prop :=
  Block w a k r ∧ ∃ i p, P < p ∧ p ≤ P+D ∧ Occ (ins w r) i p

private lemma split_count {A B : Pair → Prop} {x y : ℕ} (S : Finset Pair)
    (cover : ∀ r ∈ S, A r ∨ B r)
    (ha : ∀ T : Finset Pair, (∀ r ∈ T, A r) → T.card ≤ x)
    (hb : ∀ T : Finset Pair, (∀ r ∈ T, B r) → T.card ≤ y) : S.card ≤ x+y := by
  classical
  have a := ha (S.filter A) fun _ h => (Finset.mem_filter.mp h).2
  have b' := hb (S.filter fun r => ¬ A r) fun r h =>
    (cover r (Finset.mem_filter.mp h).1).resolve_left (Finset.mem_filter.mp h).2
  have := S.card_filter_add_card_filter_not A
  omega

private lemma band_bound (hw : SquareFree w) {a k P D : ℕ}
    (hP : 1 ≤ P) (hk : k+2*D ≤ P) (S : Finset Pair)
    (mem : ∀ r ∈ S, Loss w a k P D r) : S.card ≤ 4 := by
  apply split_count (x := 2) (y := 2)
    (A := fun r => Block w a k r ∧ Band w P D r)
    (B := fun r => Block w a k r ∧ Band w.reverse P D (flipGap w r)) S
  · intro r h
    obtain ⟨bl,i,p,hp,hp',ho⟩ := mem r h
    exact (orient hw bl.2.2 hP hp hp' ho).imp (And.intro bl) (And.intro bl)
  · intro T ht
    apply pack hw T (fun r h => (ht r h).2)
    intro r hr s hs
    have := (ht r hr).1.1
    have := (ht s hs).1.2.1
    omega
  · intro T ht
    have inj : Set.InjOn (flipGap w) ↑T := by
      intro r hr s hs e
      have eqn := congrArg Prod.fst e
      simp only [flipGap] at eqn
      have := (ht r hr).1.2.2
      have := (ht s hs).1.2.2
      have letter := congrArg Prod.snd e
      exact Prod.ext (by omega) letter
    rw [← Finset.card_image_of_injOn inj]
    apply pack (reverse_free hw) (P := P) (D := D)
    · intro r h
      obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp h
      exact (ht s hs).2
    · intro r hr s hs
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hr
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hs
      have := (ht u hu).1.2.1
      have := (ht z hz).1.1
      simp only [flipGap]
      omega

private lemma packing (hw : SquareFree w) {a m : ℕ} (hm : 1 ≤ m) (S : Finset Pair)
    (mem : ∀ r ∈ S, Loss w a (2*m) (4*m) (4*m) r) : S.card ≤ 12 := by
  apply split_count (x := 4) (y := 8)
    (A := Loss w a (2*m) (4*m) m) (B := Loss w a (2*m) (5*m) (3*m)) S
  · intro r h
    obtain ⟨bl,i,p,hp,hp',ho⟩ := mem r h
    by_cases e : p ≤ 5*m
    · exact .inl ⟨bl,i,p,hp,by omega,ho⟩
    · exact .inr ⟨bl,i,p,by omega,by omega,ho⟩
  · exact band_bound hw (by omega) (by omega)
  · intro T ht
    apply split_count (x := 4) (y := 4)
      (A := Loss w a (2*m) (5*m) m) (B := Loss w a (2*m) (6*m) (2*m)) T
    · intro r h
      obtain ⟨bl,i,p,hp,hp',ho⟩ := ht r h
      by_cases e : p ≤ 6*m
      · exact .inl ⟨bl,i,p,hp,by omega,ho⟩
      · exact .inr ⟨bl,i,p,by omega,by omega,ho⟩
    · exact band_bound hw (by omega) (by omega)
    · exact band_bound hw (by omega) (by omega)

/-! Restriction to a window. -/

private structure View (w v : Word) (d : ℕ) : Prop where
  bound : d+v.length ≤ w.length
  get : ∀ k, k < v.length → v[k]? = w[d+k]?

private lemma view_take (w : Word) (d n : ℕ) (h : d+n ≤ w.length) :
    View w ((w.drop d).take n) d := by
  have len : ((w.drop d).take n).length = n := by
    rw [List.length_take, List.length_drop]; omega
  refine ⟨by omega, ?_⟩
  intro k hk
  rw [List.getElem?_take, if_pos (by omega), List.getElem?_drop]

private lemma view_free {d : ℕ} (hw : SquareFree w) (hv : View w v d) : SquareFree v := by
  apply free
  intro i p h
  have := h.bound
  have := hv.bound
  refine noOcc hw (i := d+i) (p := p) ⟨h.pos, by omega, ?_⟩
  intro t ht
  have e := h.eq t ht
  rwa [hv.get _ (by omega), hv.get _ (by omega), ← Nat.add_assoc, ← Nat.add_assoc,
    ← Nat.add_assoc] at e

private def shift (d : ℕ) (r : Pair) : Pair := (d+r.1, r.2)

private lemma view_ins {d : ℕ} (hv : View w v d) (hr : r.1 ≤ v.length) :
    View (ins w (shift d r)) (ins v r) d := by
  have := hv.bound
  refine ⟨by rw [ins_len, ins_len]; omega, ?_⟩
  intro k hk
  rw [ins_len] at hk
  unfold ins shift
  simp only [ins_get v _ _ hr, ins_get w _ _ (show d+r.1 ≤ w.length by omega),
    Nat.add_lt_add_iff_left, Nat.add_right_inj]
  split
  · exact hv.get k (by omega)
  split
  · rfl
  rw [hv.get _ (by omega), show d+(k-1) = d+k-1 by omega]

private lemma restrict_occ {d : ℕ} (hv : View w v d) (h : Occ w i p)
    (lo : d ≤ i) (hi : i+2*p ≤ d+v.length) : Occ v (i-d) p := by
  refine ⟨h.pos, by omega, ?_⟩
  intro t ht
  rw [hv.get _ (by omega), hv.get _ (by omega),
    show d+(i-d+t) = i+t by omega, show d+(i-d+p+t) = i+p+t by omega]
  exact h.eq t ht

private def Many (w : Word) (a m : ℕ) : Prop :=
  ∃ S : Finset Pair, 12 ≤ S.card ∧ ∀ r ∈ S, Block w a m r ∧ Safe w r (4*m)

private def Scale (K : ℕ) : Prop :=
  ∀ (w : Word), SquareFree w → ∀ a, a+K-1+4*K ≤ w.length → Many w a K

private lemma base_scale (h : H2) : ∃ K, 1 ≤ K ∧ K ≤ 256 ∧ Scale K := by
  obtain ⟨K,hK,hmax,win⟩ := h
  refine ⟨K,hK,hmax,?_⟩
  intro w hw a ha
  let d := a-(8*K-1)
  let n := min w.length (a+K-1+(8*K-1)) - d
  let v := (w.drop d).take n
  have dn : d+n ≤ w.length := by unfold n d; omega
  have hv : View w v d := view_take _ _ _ dn
  have len : v.length = n := by
    simp only [v, List.length_take, List.length_drop]; omega
  have da : d ≤ a := by unfold d; omega
  have la : a-d ≤ 8*K-1 := by unfold d; omega
  have right : d+v.length = min w.length (a+K-1+(8*K-1)) := by
    rw [len]; unfold n; omega
  obtain ⟨S,hS,mem⟩ := win v (view_free hw hv) (by omega) (a-d) la
    (by omega) (by omega) (by omega)
  have inj : Function.Injective (shift d) := by
    intro r s h
    simp only [shift, Prod.mk.injEq, Nat.add_right_inj] at h
    exact Prod.ext h.1 h.2
  refine ⟨S.image (shift d), by rwa [Finset.card_image_of_injective _ inj], ?_⟩
  intro r hr
  obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hr
  obtain ⟨lo,hi,safe⟩ := mem s hs
  have gap : (shift d s).1 = d+s.1 := rfl
  have bl : Block w a K (shift d s) := ⟨by omega, by omega, by omega⟩
  refine ⟨bl, ?_⟩
  by_contra bad
  obtain ⟨i,p,hp,occ⟩ := failure bad
  obtain ⟨il,ir⟩ := through hw bl.2.2 occ
  have he := occ.bound
  rw [ins_len] at he
  exact excludes (w := v) (r := s) safe hp
    (restrict_occ (view_ins hv (r := s) (by omega)) occ
      (by unfold d at *; omega) (by rw [ins_len]; omega))

private lemma doubled {m : ℕ} (hm : 1 ≤ m) (h : Scale m) : Scale (2*m) := by
  classical
  intro w hw a ha
  obtain ⟨S,hS,hs⟩ := h w hw a (by omega)
  obtain ⟨T,hT,ht⟩ := h w hw (a+m) (by omega)
  have dis : Disjoint S T := by
    apply Finset.disjoint_left.mpr
    intro r hr hr'
    exact (Nat.not_le.mpr (hs r hr).1.2.1) (ht r hr').1.1
  let U := S ∪ T
  have size : 24 ≤ U.card := by
    unfold U
    rw [Finset.card_union_of_disjoint dis]
    omega
  have mem : ∀ r ∈ U, Block w a (2*m) r ∧ Safe w r (4*m) := by
    intro r hr
    rcases Finset.mem_union.mp hr with e | e
    · obtain ⟨⟨l,u,v⟩,safe⟩ := hs r e
      exact ⟨⟨l,by omega,v⟩,safe⟩
    · obtain ⟨⟨l,u,v⟩,safe⟩ := ht r e
      exact ⟨⟨by omega,by omega,v⟩,safe⟩
  let good := fun r => Safe w r (4*(2*m))
  have loss : (U.filter fun r => ¬ good r).card ≤ 12 := by
    apply packing hw (a := a) hm
    intro r hr
    obtain ⟨hu,bad⟩ := Finset.mem_filter.mp hr
    obtain ⟨i,p,hp,occ⟩ := failure bad
    exact ⟨(mem r hu).1,i,p,lt_of_not_ge (fun e => excludes (mem r hu).2 e occ),by omega,occ⟩
  refine ⟨U.filter good, ?_, ?_⟩
  · have := U.card_filter_add_card_filter_not good
    omega
  · intro r hr
    obtain ⟨hu,e⟩ := Finset.mem_filter.mp hr
    exact ⟨(mem r hu).1,e⟩

-- Recursing on half the requested cutoff selects the largest dyadic scale below it.
private lemma select_scale {K : ℕ} (hK : 1 ≤ K) (base : Scale K)
    (B : ℕ) (hb : K ≤ B) : ∃ m, 1 ≤ m ∧ m ≤ B ∧ B < 2*m ∧ Scale m := by
  induction B using Nat.strong_induction_on with
  | h B ih =>
    by_cases e : B < 2*K
    · exact ⟨K,hK,hb,e,base⟩
    obtain ⟨m,hm,lo,hi,h⟩ := ih (B/2) (by omega) (by omega)
    exact ⟨2*m,by omega,by omega,by omega,doubled hm h⟩

private lemma pick {B : ℕ} (S : Finset Pair) (hS : 1 < S.card)
    (h : ∀ r ∈ S, r.1 ≤ B ∧ Safe w r (2*B)) : Two w B := by
  obtain ⟨r,hr,s,hs,e⟩ := Finset.one_lt_card.mp hS
  exact ⟨r,s,e,(h r hr).1,(h s hs).1,(h r hr).2,(h s hs).2⟩

private lemma large {K B : ℕ} (hK : 1 ≤ K) (base : Scale K) (hb : K ≤ B)
    (hw : SquareFree w) (hn : 5*B-1 ≤ w.length) : Two w B := by
  obtain ⟨m,hm,lo,hi,h⟩ := select_scale hK base B hb
  obtain ⟨S,hS,mem⟩ := h w hw 0 (by omega)
  apply pick S (by omega)
  intro r hr
  obtain ⟨⟨_,u,_⟩,safe⟩ := mem r hr
  exact ⟨by omega, fun i p hp hl => safe i p hp (by omega)⟩

/-! Prefix certificates. A loss outside the prefix has a long right match.
The second loss has period at least n+2-b, then the excess over b doubles. -/

private def Late (w : Word) (n b : ℕ) (r : Pair) (p : ℕ) : Prop :=
  r.1 ≤ b ∧ b < p ∧ ∃ i, n+2 ≤ i+2*p ∧ Hit w r i p

private lemma late_of (hw : SquareFree w) (hn : n ≤ w.length) (hb : 1 ≤ b)
    (hbn : 3*b ≤ n+1) (hr : r.1 ≤ b) (hs : SquareFree (ins (w.take n) r))
    (bad : ¬ Safe w r L) : ∃ p, p ≤ L ∧ Late w n b r p := by
  obtain ⟨i,p,hp,occ⟩ := failure bad
  have hi := (through hw (by omega) occ).1
  have hv : View w (w.take n) 0 := by simpa using view_take w 0 n (by omega)
  have len : (w.take n).length = n := by rw [List.length_take]; omega
  have he : n+2 ≤ i+2*p := by
    by_contra! h
    have e := view_ins hv (r := r) (by omega)
    have idr : shift 0 r = r := by simp [shift]
    rw [idr] at e
    exact noOcc hs (restrict_occ e occ (by omega) (by rw [ins_len]; omega))
  exact ⟨p,hp,hr,by omega,i,he,hit_of hw (by omega) occ (by omega) (by omega)⟩

private lemma late_ne (hw : SquareFree w) (hr : Late w n b r p)
    (hs : Late w n b s p) (hne : r ≠ s) : False := by
  obtain ⟨a,l,i,_,u⟩ := hr
  obtain ⟨c,_,j,_,z⟩ := hs
  rcases le_total r.1 s.1 with e | e
  · have := (equal_period hw u z hne e).1
    omega
  · have := (equal_period hw z u hne.symm e).1
    omega

private lemma late_growth (hw : SquareFree w) (hr : Late w n b r p)
    (hs : Late w n b s q) (lt : p < q) : n+2 ≤ q+b ∧ 2*p ≤ q+b := by
  obtain ⟨a,l,i,hi,u⟩ := hr
  obtain ⟨c,_,j,_,z⟩ := hs
  have he := z.bound
  suffices i+2*p ≤ q+b by omega
  by_contra! h
  apply overlap hw (a := b) lt (by omega)
  intro k hk hk'
  exact (u.right k (by omega) (by omega)).symm.trans (z.right k (by omega) (by omega))

private lemma threshold (hw : SquareFree w) (f : Pair → ℕ) (k : ℕ) (S : Finset Pair)
    (size : k+2 ≤ S.card) (mem : ∀ r ∈ S, Late w n b r (f r)) :
    ∃ r ∈ S, b+(n+2-2*b)*2^k ≤ f r := by
  induction k generalizing S with
  | zero =>
    obtain ⟨r,hr,s,hs,e⟩ := Finset.one_lt_card.mp (show 1 < S.card by omega)
    have a := mem r hr
    have c := mem s hs
    rw [pow_zero, mul_one]
    rcases lt_trichotomy (f r) (f s) with h | h | h
    · have := (late_growth hw a c h).1
      have := c.2.1
      exact ⟨s,hs,by omega⟩
    · exact (late_ne hw (h ▸ a) c e).elim
    · have := (late_growth hw c a h).1
      have := a.2.1
      exact ⟨r,hr,by omega⟩
  | succ k ih =>
    obtain ⟨r,hr,top⟩ := S.exists_max_image f (Finset.card_pos.mp (by omega))
    have := Finset.card_erase_add_one hr
    obtain ⟨s,hs,hk⟩ := ih (S.erase r) (by omega)
      (fun s h => mem s (Finset.mem_erase.mp h).2)
    obtain ⟨e,hs'⟩ := Finset.mem_erase.mp hs
    have a := mem s hs'
    have c := mem r hr
    have lt : f s < f r := lt_of_le_of_ne (top s hs') fun eq => late_ne hw (eq ▸ a) c e
    have := (late_growth hw a c lt).2
    refine ⟨r,hr,?_⟩
    rw [pow_succ, ← Nat.mul_assoc]
    omega

private lemma certificate {B : ℕ} (hw : SquareFree w) (hn : n ≤ w.length)
    (hb : 1 ≤ b) (hb' : b ≤ B) (hbn : 3*b ≤ n+1) (S : Finset Pair)
    (size : 3 ≤ S.card) (bound : 2*B < b+(n+2-2*b)*2^(S.card-3))
    (mem : ∀ r ∈ S, r.1 ≤ b ∧ SquareFree (ins (w.take n) r)) : Two w B := by
  classical
  let good := fun r => Safe w r (2*B)
  apply pick (S.filter good)
  · by_contra! small
    let T := S.filter fun r => ¬ good r
    have sum : (S.filter good).card + T.card = S.card := S.card_filter_add_card_filter_not good
    have losses : ∀ r ∈ T, ∃ p, p ≤ 2*B ∧ Late w n b r p := by
      intro r hr
      obtain ⟨h,bad⟩ := Finset.mem_filter.mp hr
      exact late_of hw hn hb hbn (mem r h).1 (mem r h).2 bad
    choose! f hf using losses
    obtain ⟨r,hr,h⟩ := threshold hw f (S.card-3) T (by omega)
      (n := n) (b := b) (fun s hs => (hf s hs).2)
    exact (not_lt_of_ge (h.trans (hf r hr).1)) bound
  · intro r hr
    obtain ⟨h,safe⟩ := Finset.mem_filter.mp hr
    exact ⟨(mem r h).1.trans hb',safe⟩

-- The two short seeds are evaluated by the kernel over the four-letter alphabet.
private instance instFree (w : Word) : Decidable (SquareFree w) := by
  unfold SquareFree
  infer_instance

private def pool (v : Word) (b : ℕ) : Finset Pair :=
  ((Finset.range (b+1)) ×ˢ (Finset.univ : Finset (Fin 4))).filter fun r => SquareFree (ins v r)

private lemma seed : 5 ≤ (pool [0,1,2] 1).card := by decide +kernel

private lemma seed5 : ∀ x y : Fin 4, SquareFree [0,1,2,x,y] →
    6 ≤ (pool [0,1,2,x,y] 2).card := by decide +kernel

private lemma pool_mem (v : Word) (b : ℕ) (r : Pair) (h : r ∈ pool v b) :
    r.1 ≤ b ∧ SquareFree (ins v r) := by
  obtain ⟨e,safe⟩ := Finset.mem_filter.mp h
  exact ⟨Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_product.mp e).1),safe⟩

private lemma prefix_free (hw : SquareFree w) (hn : n ≤ w.length) :
    SquareFree (w.take n) := by
  apply view_free (d := 0) hw
  simpa using view_take w 0 n (by omega)

private lemma small {B : ℕ} (hb : 1 ≤ B) (hu : B ≤ 10)
    (hw : SquareFree w) (hn : 5*B-1 ≤ w.length) (op : w.take 3 = [0,1,2]) : Two w B := by
  by_cases h : B ≤ 6
  · have size : 5 ≤ (pool (w.take 3) 1).card := by rw [op]; exact seed
    refine certificate hw (n := 3) (b := 1) (by omega) le_rfl hb (by decide)
      (pool (w.take 3) 1) (by omega) ?_ (pool_mem _ _)
    have e : 2^2 ≤ 2^((pool (w.take 3) 1).card-3) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    omega
  · have eqn : w.take 5 = [(0 : Fin 4),1,2,w[3]'(by omega),w[4]'(by omega)] := by
      rw [List.take_succ_eq_append_getElem (show 4 < w.length by omega),
        List.take_succ_eq_append_getElem (show 3 < w.length by omega), op]
      rfl
    have size : 6 ≤ (pool (w.take 5) 2).card := by
      have e := prefix_free hw (n := 5) (by omega)
      rw [eqn] at e ⊢
      exact seed5 _ _ e
    refine certificate hw (n := 5) (b := 2) (by omega) (by decide) (by omega) (by decide)
      (pool (w.take 5) 2) (by omega) ?_ (pool_mem _ _)
    have e : 2^3 ≤ 2^((pool (w.take 5) 2).card-3) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    omega

private lemma bounded (h : H1) {B : ℕ} (hb : 1 ≤ B) (hu : B ≤ 256)
    (hw : SquareFree w) (hn : 5*B-1 ≤ w.length) (op : w.take 3 = [0,1,2]) : Two w B := by
  by_cases e : B ≤ 10
  · exact small hb e hw hn op
  have len : (w.take 32).length = 32 := by rw [List.length_take]; omega
  obtain ⟨n,b,S,hN,hb₁,hb₂,hbn,size,bound,mem⟩ := h _ len
    (by rw [List.take_take]; exact op) (prefix_free hw (by omega))
  apply certificate hw (n := n) (b := b) (by omega) hb₁ (by omega) hbn S size (by omega)
  intro r hr
  have m := mem r hr
  rw [List.take_take (i := n) (j := 32), Nat.min_eq_left hN] at m
  exact m

/-! Normalize the opening by three swaps, then pull both choices back. -/

private lemma permute (a b c : Fin 4) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    ∃ e : Equiv.Perm (Fin 4), e a = 0 ∧ e b = 1 ∧ e c = 2 := by
  let u := Equiv.swap a 0
  have ua : u a = 0 := Equiv.swap_apply_left _ _
  let v := u.trans (Equiv.swap (u b) 1)
  have va : v a = 0 := (Equiv.swap_apply_of_ne_of_ne (u.injective.ne ab)
    (show u a ≠ 1 by rw [ua]; decide)).trans ua
  have vb : v b = 1 := Equiv.swap_apply_left _ _
  refine ⟨v.trans (Equiv.swap (v c) 2), ?_, ?_, Equiv.swap_apply_left _ _⟩
  · exact (Equiv.swap_apply_of_ne_of_ne (v.injective.ne ac)
      (show v a ≠ 2 by rw [va]; decide)).trans va
  · exact (Equiv.swap_apply_of_ne_of_ne (v.injective.ne bc)
      (show v b ≠ 2 by rw [vb]; decide)).trans vb

private lemma normalize (hw : SquareFree w) (hne : w[0]? ≠ w[2]?) (hn : 3 ≤ w.length) :
    ∃ e : Equiv.Perm (Fin 4), (w.map e).take 3 = [0,1,2] := by
  match w with
  | a :: b :: c :: tail =>
    have ab : a ≠ b := by
      intro h
      exact noOcc hw (i := 0) (p := 1)
        ⟨le_rfl,by simp,by
          intro t ht
          have : t = 0 := by omega
          subst t
          simp [h]⟩
    have bc : b ≠ c := by
      intro h
      exact noOcc hw (i := 1) (p := 1)
        ⟨le_rfl,by simp,by
          intro t ht
          have : t = 0 := by omega
          subst t
          simp [h]⟩
    obtain ⟨e,x,y,z⟩ := permute a b c ab (by simpa using hne) bc
    exact ⟨e,by simp [x,y,z]⟩
  | [] | [_] | [_,_] => simp at hn

private lemma map_free (hw : SquareFree w) (e : Equiv.Perm (Fin 4)) :
    SquareFree (w.map e) := by
  intro i hi p hp he eqn
  simp only [List.length_map] at hi hp he
  rw [← List.map_drop, ← List.map_drop, ← List.map_take, ← List.map_take] at eqn
  exact hw i hi p hp he (List.map_injective_iff.mpr e.injective eqn)

private lemma pull (e : Equiv.Perm (Fin 4)) (h : Safe (w.map e) r L) :
    Safe w (r.1,e.symm r.2) L := by
  intro i p hp hl he eqn
  have m : (ins w (r.1,e.symm r.2)).map e = ins (w.map e) r := by
    simp [ins, List.map_take, List.map_drop]
  apply h i p hp hl (by simpa only [List.length_map] using he)
  intro t ht
  rw [← m, List.getElem?_map, List.getElem?_map, eqn t ht]

theorem main : H1 → H2 → OMA.R_extremal_square_free_four_letters_R2.H1 := by
  intro h₁ h₂ B hb w hw hne hn
  obtain ⟨K,hK,hmax,base⟩ := base_scale h₂
  by_cases h : K ≤ B
  · exact large hK base h hw hn
  obtain ⟨e,op⟩ := normalize hw hne (by omega)
  obtain ⟨r,s,ne,a,c,u,v⟩ := bounded h₁ hb (by omega) (map_free hw e)
    (by rw [List.length_map]; exact hn) op
  refine ⟨(r.1,e.symm r.2),(s.1,e.symm s.2),?_,a,c,pull e u,pull e v⟩
  intro eqn
  obtain ⟨x,y⟩ := Prod.mk.inj eqn
  exact ne (Prod.ext x (e.symm.injective y))

end OMA.R_extremal_square_free_four_letters_R2_H1_R2
