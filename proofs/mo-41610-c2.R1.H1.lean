import OMAReductions.R_mo_41610_c2_R1
import Mathlib
-- Credit: @Qwert-ly

open Function Set Metric Filter
open scoped Topology Real
noncomputable section
namespace Strip41610

/-!
Use the exponential map to turn a small annular restriction of the
given path into a uniformly small perturbation of a strip in the plane.
We extend this perturbation with bounded displacement. For the right end
of the strip, conjugate a tapered translation by the perturbation, then
postcompose with a fixed shift that restores the full translation at
infinity. At the identity parameter these two shifts add up to exactly
one on the end. Iterate this operation on overlapping strips. Reflect
the construction for the left end.

Radially compactifying this bounded displacement gives an embedding
fixed on the unit circle. The compactification and its inverse are
unchanged on the half disk. Transport the result through an injective
exponential chart chosen to put the given inner disk inside this part.
-/

private def slab (b : ℝ) := {z : ℂ | |z.re| ≤ b}

private structure Chart (J : Set ℝ) (a : ℝ) (f g : ℝ × ℂ → ℂ) : Prop where
  mem : a ∈ J
  cf : ContinuousOn f (J ×ˢ slab 10)
  cg : ContinuousOn g (J ×ˢ slab 10)
  small : ∀ t ∈ J, ∀ z ∈ slab 10, ‖f (t,z) - z‖ ≤ 1/20
  back : ∀ t ∈ J, ∀ z ∈ slab 10, ‖g (t,z) - z‖ ≤ 1/20
  fg : ∀ t ∈ J, ∀ z ∈ slab 9, f (t,g (t,z)) = z
  gf : ∀ t ∈ J, ∀ z ∈ slab 9, g (t,f (t,z)) = z
  base : ∀ z ∈ slab 10, f (a,z) = z

private def w (x : ℝ) := max 0 (min 1 (min (x-1) ((7-x)/2)))
private def d (x : ℝ) := max 0 (min 1 (x-6))
private def shift (l : ℝ → ℝ) (z : ℂ) := z + (l z.re : ℂ)

private lemma wc (x : ℝ) : 0 ≤ w x ∧ w x ≤ 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left ..)⟩

private lemma dc (x : ℝ) : 0 ≤ d x ∧ d x ≤ 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left ..)⟩

private lemma full (x : ℝ) (h : 2 ≤ x) (k : x ≤ 5) : w x = 1 := by
  unfold w
  rw [min_eq_left (le_min (by linarith) (by linarith)),max_eq_right zero_le_one]

private lemma sw : StrictMono (fun x => x + w x) := by
  intro x y h
  have hh : w x ≤ w y + (y-x)/2 := by
    unfold w
    rw [add_comm (max ..) _, add_max, add_min, add_min]
    exact max_le_max (by linarith) (min_le_min (by linarith)
      (min_le_min (by linarith) (by linarith)))
  dsimp
  linarith

private lemma sd : StrictMono (fun x => x + d x) := by
  intro x y h
  exact add_lt_add_of_lt_of_le h (max_le_max le_rfl (min_le_min le_rfl
    (by linarith)))

private lemma shift_inj {l : ℝ → ℝ} (h : StrictMono (fun x => x + l x)) :
    Injective (shift l) := by
  intro x y e
  have he := congrArg Complex.re e
  simp only [shift, Complex.add_re, Complex.ofReal_re] at he
  unfold shift at e
  rw [h.injective he] at e
  exact add_right_cancel e

private lemma coord {x y : ℂ} (h : ‖x-y‖ ≤ 1/20) :
    y.re - 1/20 ≤ x.re ∧ x.re ≤ y.re + 1/20 := by
  have k := abs_le.mp ((Complex.abs_re_le_norm _).trans h)
  rw [Complex.sub_re] at k
  constructor <;> linarith

private lemma sm {b : ℝ} {z : ℂ} (h : -b ≤ z.re) (k : z.re ≤ b) : z ∈ slab b :=
  abs_le.mpr ⟨h,k⟩

variable {J : Set ℝ} {a : ℝ} {f g : ℝ × ℂ → ℂ}

/- On the interval from 2 to 5, the first shift adds one. Between 5
and 7 it tapers to zero. The second shift begins at 6, so a collar
remains where the step is exactly conjugate to translation by one. -/
private def middle (f g : ℝ × ℂ → ℂ) (t : ℝ) (z : ℂ) :=
  if z.re ∈ Icc 0 8 then f (t,shift w (g (t,z))) else z

private def step (f g : ℝ × ℂ → ℂ) (t : ℝ) (z : ℂ) :=
  shift d (middle f g t z)

namespace Chart
variable (h : Chart J a f g) {t : ℝ} (ht : t ∈ J) {z : ℂ}
include h ht

private lemma prep (hz : z.re ∈ Icc 0 8) :
    g (t,z) ∈ slab 9 ∧ shift w (g (t,z)) ∈ slab 9 ∧
      ‖middle f g t z - z - (w (g (t,z)).re : ℂ)‖ ≤ 1/10 := by
  have ⟨l,u⟩ := hz
  have b := h.back t ht z (sm (by linarith) (by linarith))
  obtain ⟨p,q⟩ := coord b
  have k : shift w (g (t,z)) ∈ slab 9 := by
    have r := sw (show (g (t,z)).re < 9 by linarith)
    norm_num [w] at r
    rw [show slab 9 = {x : ℂ | |x.re| ≤ 9} from rfl]
    simp only [mem_ofPred_eq,shift,Complex.add_re,Complex.ofReal_re,abs_le]
    constructor
    · linarith [(wc (g (t,z)).re).1]
    · simpa [w] using r.le
  refine ⟨sm (by linarith) (by linarith), k, ?_⟩
  have hk : shift w (g (t,z)) ∈ slab 10 :=
    (show |(shift w (g (t,z))).re| ≤ 9 from k).trans (by norm_num)
  rw [middle,if_pos hz,show f (t,shift w (g (t,z))) - z - (w (g (t,z)).re : ℂ) =
    (f (t,shift w (g (t,z))) - shift w (g (t,z))) + (g (t,z) - z) by unfold shift; abel]
  exact (norm_add_le _ _).trans (by linarith [h.small t ht _ hk])

private lemma idle (hz : z.re ∈ Icc 0 8) (e : z.re ≤ 1/2 ∨ 15/2 ≤ z.re) :
    middle f g t z = z := by
  have ⟨l,u⟩ := hz
  obtain ⟨p,q⟩ := coord (h.back t ht z (sm (by linarith) (by linarith)))
  have hw : w (g (t,z)).re = 0 := by
    apply max_eq_left
    rcases e with e|e
    · exact (min_le_right _ _).trans ((min_le_left _ _).trans (by linarith))
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans (by linarith))
  simp only [middle,if_pos hz,shift,hw,Complex.ofReal_zero,add_zero]
  exact h.fg t ht z (sm (by linarith) (by linarith))

private lemma stays (hz : z.re ∈ Icc 0 8) : (middle f g t z).re ∈ Icc 0 8 := by
  by_cases e : z.re ≤ 1/2 ∨ 15/2 ≤ z.re
  · rwa [h.idle ht hz e]
  push Not at e
  have b := (h.prep ht hz).2.2
  have r := abs_le.mp ((Complex.abs_re_le_norm _).trans b)
  simp only [Complex.sub_re,Complex.ofReal_re] at r
  obtain ⟨p,q⟩ := coord (h.back t ht z (sm (by linarith) (by linarith)))
  have k := sw (show (g (t,z)).re < 38/5 by linarith)
  have hw : w (38/5) = 0 := by norm_num [w]
  dsimp only at k
  rw [hw] at k
  constructor <;> linarith [(wc (g (t,z)).re).1]

private lemma inject : Injective (step f g t) := by
  suffices hi : Injective (middle f g t) from (shift_inj sd).comp hi
  intro x y e
  by_cases hx : x.re ∈ Icc 0 8
  · have hy : y.re ∈ Icc 0 8 := by
      by_contra hn
      have he := h.stays ht hx
      rw [e,show middle f g t y = y from if_neg hn] at he
      exact hn he
    rw [middle,if_pos hx,middle,if_pos hy] at e
    have eq := congrArg (fun u => g (t,u)) e
    rw [h.gf t ht _ (h.prep ht hx).2.1,h.gf t ht _ (h.prep ht hy).2.1] at eq
    have e' := congrArg (fun u => f (t,u)) (shift_inj sw eq)
    rw [h.fg t ht _ (sm (by linarith [hx.1]) (by linarith [hx.2])),
      h.fg t ht _ (sm (by linarith [hy.1]) (by linarith [hy.2]))] at e'
    exact e'
  rw [middle,if_neg hx] at e
  by_cases hy : y.re ∈ Icc 0 8
  · exact (hx (e.symm ▸ h.stays ht hy)).elim
  exact e.trans (if_neg hy)

private lemma go (hz : 2 ≤ z.re) (hu : z.re ≤ 7/2) :
    step f g t (f (t,z)) = f (t,z+1) := by
  have hs : z ∈ slab 9 := sm (by linarith) (by linarith)
  have b := coord (h.small t ht z (sm (by linarith) (by linarith)))
  have b' := coord (h.small t ht (z+1) (sm (by simp; linarith) (by simp; linarith)))
  simp only [Complex.add_re,Complex.one_re] at b'
  have hd : d (f (t,z+1)).re = 0 := max_eq_left ((min_le_right _ _).trans (by linarith))
  rw [step,middle,if_pos (show (f (t,z)).re ∈ Icc 0 8 from ⟨by linarith,by linarith⟩),
    h.gf t ht z hs,shift,shift,full _ hz (by linarith),Complex.ofReal_one,hd,
    Complex.ofReal_zero,add_zero]

omit ht in
private lemma cont : ContinuousOn (fun p : ℝ × ℂ => step f g p.1 p.2) (J ×ˢ univ) := by
  have cd : Continuous (shift d) := by unfold shift d; fun_prop
  have cw : Continuous (shift w) := by unfold shift w; fun_prop
  apply cd.comp_continuousOn (f := fun p : ℝ × ℂ => middle f g p.1 p.2)
  let S := {p : ℝ × ℂ | p.2.re ∈ Icc 0 8}
  have cl : IsClosed S := isClosed_Icc.preimage (by fun_prop : Continuous (fun p : ℝ × ℂ => p.2.re))
  have aux (p : ℝ × ℂ) (_hp : p ∈ S) (hn : p ∈ closure Sᶜ) :
      p.2.re ≤ 1/2 ∨ 15/2 ≤ p.2.re := by
    by_contra! he
    have hh : p ∈ interior S := mem_interior_iff_mem_nhds.mpr
      ((show Continuous (fun p : ℝ × ℂ => p.2.re) by fun_prop).continuousAt.preimage_mem_nhds
        (Icc_mem_nhds (by linarith : 0 < p.2.re) (by linarith : p.2.re < 8)))
    exact (show p ∉ interior S by rwa [closure_compl] at hn) hh
  apply ContinuousOn.if
  · intro p hp
    have hs : p ∈ S := cl.closure_eq ▸ hp.2.1
    have hh := h.idle hp.1.1 hs (aux p hs (by rw [closure_compl]; exact hp.2.2))
    change p.2.re ∈ Icc 0 8 at hs
    rwa [middle,if_pos hs] at hh
  · change ContinuousOn _ ((J ×ˢ univ) ∩ closure S)
    rw [cl.closure_eq]
    have cg := h.cg.mono (show (J ×ˢ univ) ∩ S ⊆ J ×ˢ slab 10 by
      rintro p ⟨hp,hq⟩
      change p.2.re ∈ Icc 0 8 at hq
      exact ⟨hp.1,sm (by linarith [hq.1]) (by linarith [hq.2])⟩)
    refine h.cf.comp (continuousOn_fst.prodMk (cw.comp_continuousOn cg)) ?_
    intro p hp
    exact ⟨hp.1.1,(show |(shift w (g p)).re| ≤ 9 from
      (h.prep hp.1.1 hp.2).2.1).trans (by norm_num)⟩
  · exact continuousOn_snd

omit h ht in
private lemma straight (x : ℝ) (hx : 2 ≤ x) : w x + d (x + w x) = 1 := by
  rcases le_or_gt x 5 with b|b
  · rw [full x hx b]
    unfold d
    rw [max_eq_left ((min_le_right _ _).trans (by linarith))]
    ring
  rcases le_or_gt x 7 with c|c
  · have hw : w x = (7-x)/2 := by
      unfold w
      rw [min_eq_right (by linarith : (7-x)/2 ≤ x-1),
        min_eq_right (by linarith),max_eq_right (by linarith)]
    rw [hw]
    unfold d
    rw [min_eq_right (by linarith),max_eq_right (by linarith)]
    ring
  · have hw : w x = 0 := max_eq_left
      ((min_le_right _ _).trans ((min_le_right _ _).trans (by linarith)))
    rw [hw]
    unfold d
    rw [min_eq_left (by linarith),max_eq_right zero_le_one,zero_add]

omit ht in
private lemma initial (hz : 2 ≤ z.re) : step f g a z = z+1 := by
  have e : middle f g a z = shift w z := by
    by_cases k : z.re ∈ Icc 0 8
    · have hg : g (a,z) = z := by
        have hh := h.gf a h.mem z (sm (by linarith) (by linarith [k.2]))
        rwa [h.base z (sm (by linarith) (by linarith [k.2]))] at hh
      have hs := (h.prep h.mem k).2.1
      rw [hg] at hs
      rw [middle,if_pos k,hg,h.base _ ((show |(shift w z).re| ≤ 9 from hs).trans (by norm_num))]
    have b : 8 < z.re := lt_of_not_ge fun u => k ⟨by linarith,u⟩
    have hw : w z.re = 0 := max_eq_left
      ((min_le_right _ _).trans ((min_le_right _ _).trans (by linarith)))
    simp [middle,k,shift,hw]
  rw [step,e,shift,shift,Complex.add_re,Complex.ofReal_re,add_assoc,← Complex.ofReal_add,
    straight _ hz,Complex.ofReal_one]

omit h ht in
private lemma far (hz : 8 < z.re) : step f g t z = z+1 := by
  have hn : z.re ∉ Icc 0 8 := fun e => hz.not_ge e.2
  have hd : d z.re = 1 := by
    unfold d
    rw [min_eq_left (by linarith),max_eq_right zero_le_one]
  simp [step,middle,hn,shift,hd]

private lemma advance (hz : 21/10 ≤ z.re) :
    z.re + 1/2 ≤ (step f g t z).re ∧ ‖step f g t z - (z+1)‖ ≤ 4 := by
  by_cases b : 8 < z.re
  · rw [far b]
    norm_num
  have k : z.re ∈ Icc 0 8 := ⟨by linarith,le_of_not_gt b⟩
  have hh := (h.prep ht k).2.2
  have p := abs_le.mp ((Complex.abs_re_le_norm _).trans hh)
  simp only [Complex.sub_re,Complex.ofReal_re] at p
  obtain ⟨q,r⟩ := coord (h.back t ht z (sm (by linarith) (by linarith)))
  let x := (g (t,z)).re
  let y := (middle f g t z).re
  have hy : x + w x ≤ y + 3/20 := by unfold x y; linarith
  have hd : d (x+w x) ≤ d y + 3/20 := by
    unfold d
    rw [add_comm (max ..) _, add_max, add_min]
    exact max_le_max (by norm_num) (min_le_min (by norm_num) (by linarith))
  constructor
  · rw [step,shift,Complex.add_re,Complex.ofReal_re]
    have hs := straight x (by unfold x; linarith)
    unfold x at hs hd
    unfold y at hd
    linarith
  · have h1 : ‖(w x : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real,Real.norm_of_nonneg (wc x).1]
      exact (wc x).2
    have h2 : ‖(d y : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real,Real.norm_of_nonneg (dc y).1]
      exact (dc y).2
    rw [show step f g t z - (z+1) =
        (middle f g t z - z - (w x : ℂ)) + (w x : ℂ) + (d y : ℂ) - 1 by
      unfold step shift y; abel]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one]
    have he := norm_add_le (middle f g t z - z - (w x : ℂ)) (w x : ℂ)
    have he' := norm_add_le (middle f g t z - z - (w x : ℂ) + (w x : ℂ)) (d y : ℂ)
    unfold x at he he' h1 ⊢
    linarith

private lemma travel (hz : 21/10 ≤ z.re) (n : ℕ) :
    z.re + n/2 ≤ ((step f g t)^[n] z).re ∧
    ‖(step f g t)^[n] z - (z+n)‖ ≤ 4 * min (n : ℝ) 12 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [iterate_succ_apply']
    let y := (step f g t)^[n] z
    have hy : z.re + n/2 ≤ y.re := ih.1
    have hn : 0 ≤ (n : ℝ) := by positivity
    have hh := h.advance ht (show 21/10 ≤ y.re by linarith)
    push_cast
    refine ⟨by change z.re + ((n:ℝ)+1)/2 ≤ (step f g t y).re; linarith [hh.1],?_⟩
    rcases le_or_gt 12 (n : ℝ) with b|b
    · rw [far (z := y) (show 8 < y.re by linarith), ← add_assoc,add_sub_add_right_eq_sub,
        min_eq_right (by linarith)]
      exact ih.2.trans (by gcongr; exact min_le_right _ _)
    · rw [show step f g t y - (z + (↑n + 1)) =
        (step f g t y - (y+1)) + (y - (z+n)) by abel]
      have kn : n + 1 ≤ 12 := by exact Nat.succ_le_of_lt (by exact_mod_cast b)
      rw [min_eq_left (by exact_mod_cast kn)]
      have ih' : ‖y - (z+n)‖ ≤ 4 * (n:ℝ) := ih.2.trans
        (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num))
      exact (norm_add_le _ _).trans (by linarith [hh.2])

end Chart

/- Index zero covers the core. Index n > 0 uses the translate by n
of the open interval from 9/4 to 7/2. The extra overlap allows the
same formula to be used on a neighborhood of each point. -/
private def ok (z : ℂ) (n : ℕ) : Prop :=
  0 ≤ z.re ∧ z.re - n < 7/2 ∧ (n = 0 ∨ 9/4 < z.re - n)

private lemma exists_ok (z : ℂ) (hz : 0 ≤ z.re) : ∃ n, ok z n := by
  by_cases e : z.re < 7/2
  · exact ⟨0,hz,by simpa using e,.inl rfl⟩
  let n := ⌊z.re - 7/3⌋₊
  have h : (n:ℝ) ≤ z.re - 7/3 := Nat.floor_le (by linarith)
  have h' : z.re - 7/3 < (n:ℝ)+1 := Nat.lt_floor_add_one _
  exact ⟨n,hz,by linarith,.inr (by linarith)⟩

private def valAt (f g : ℝ × ℂ → ℂ) (t : ℝ) (z : ℂ) (n : ℕ) :=
  (step f g t)^[n] (f (t,z-n))

private def half (f g : ℝ × ℂ → ℂ) (p : ℝ × ℂ) :=
  if e : 0 ≤ p.2.re then valAt f g p.1 p.2 (exists_ok _ e).choose else 0

private lemma ok.low {z : ℂ} {n : ℕ} (e : ok z n) : 0 ≤ (z-n).re := by
  simp only [Complex.sub_re,Complex.natCast_re]
  rcases e.2.2 with b|b
  · simpa [b] using e.1
  · linarith

private lemma ok.high {z : ℂ} {n : ℕ} (e : ok z n) : (z-n).re < 7/2 := by
  simpa using e.2.1

namespace Chart
variable (h : Chart J a f g) {t : ℝ} (ht : t ∈ J) {z : ℂ}
include h ht

private lemma value {n : ℕ} (e : ok z n) : half f g (t,z) = valAt f g t z n := by
  suffices hh : ∀ i j, ok z i → ok z j → i ≤ j → valAt f g t z i = valAt f g t z j by
    simp only [half,dif_pos e.1]
    have q := (exists_ok _ e.1).choose_spec
    exact (le_total _ _).elim (hh _ _ q e) (fun b => (hh _ _ e q b).symm)
  intro i j p q hij
  rcases hij.eq_or_lt with rfl|b
  · rfl
  have hv := q.2.2.resolve_left (by omega)
  have hji : j = i+1 := by
    have hh : (j:ℝ) < i + 2 := by linarith [p.2.1]
    have : j < i + 2 := by exact_mod_cast hh
    omega
  subst j
  have hl : 2 ≤ (z-↑(i+1 : ℕ)).re := by
    simp only [Complex.sub_re,Complex.natCast_re]; linarith
  unfold valAt
  rw [iterate_succ_apply,h.go ht hl q.high.le,Nat.cast_add,Nat.cast_one,
    show z - ((i:ℂ)+1) + 1 = z-i by abel]

private lemma core (hz : 0 ≤ z.re) (hu : z.re < 7/2) : half f g (t,z) = f (t,z) := by
  simpa [valAt] using h.value ht (show ok z 0 from ⟨hz,by simpa using hu,.inl rfl⟩)

private lemma tail {n : ℕ} (e : ok z (n+1)) :
    3 < (valAt f g t z (n+1)).re ∧
      ‖valAt f g t z (n+1) - z‖ ≤ 50 := by
  let x := z - ((n+1 : ℕ) : ℂ)
  have hx : 9/4 < x.re := by
    simpa [x] using e.2.2.resolve_left (by omega)
  have hu : x.re < 7/2 := e.high
  have hk := h.small t ht x (sm (by linarith) (by linarith))
  have hp : 21/10 ≤ (f (t,x)).re := by linarith [coord hk]
  have b := h.travel ht hp (n+1)
  have he := h.go ht (show 2 ≤ x.re by linarith) hu.le
  have q := coord (h.small t ht (x+1) (sm (by simp; linarith) (by simp; linarith)))
  simp only [Complex.add_re,Complex.one_re] at q
  have hr : 16/5 ≤ (f (t,x+1)).re := by linarith
  constructor
  · unfold valAt
    rw [iterate_succ_apply,he]
    have r := (h.travel ht (show 21/10 ≤ (f (t,x+1)).re by linarith) n).1
    linarith [(show (0:ℝ) ≤ n by positivity)]
  · change ‖(step f g t)^[n+1] (f (t,x)) - z‖ ≤ 50
    have heq : f (t,x) + ↑(n+1 : ℕ) - z = f (t,x) - x := by unfold x; abel
    have hh := dist_triangle ((step f g t)^[n+1] (f (t,x))) (f (t,x) + ↑(n+1 : ℕ)) z
    simp only [dist_eq_norm,heq] at hh
    linarith [b.2, min_le_right ((↑(n+1 : ℕ)) : ℝ) 12]

private lemma sep {x y : ℂ} (hx : 0 ≤ x.re) (hx' : x.re < 7/2)
    (hy : 9/4 < y.re) (hy' : y.re < 7/2) (n : ℕ)
    (e : f (t,x) = (step f g t)^[n+1] (f (t,y))) : x = y + ↑(n+1 : ℕ) := by
  rw [iterate_succ_apply,h.go ht (by linarith) hy'.le] at e
  cases n with
  | zero =>
    have q := congrArg (fun u => g (t,u)) e
    change g (t,f (t,x)) = g (t,f (t,y+1)) at q
    rw [h.gf t ht _ (sm (by linarith) (by linarith)),
      h.gf t ht _ (sm (by simp; linarith) (by simp; linarith))] at q
    simpa using q
  | succ n =>
    have q := coord (h.small t ht (y+1) (sm (by simp; linarith) (by simp; linarith)))
    simp only [Complex.add_re,Complex.one_re] at q
    have r := (h.travel ht (show 21/10 ≤ (f (t,y+1)).re by linarith) (n+1)).1
    rw [← e] at r
    push_cast at r
    exfalso
    linarith [coord (h.small t ht x (sm (by linarith) (by linarith))),
      (show 0 ≤ (n:ℝ) by positivity)]

private lemma hi : InjOn (fun z => half f g (t,z)) {z : ℂ | 0 ≤ z.re} := by
  suffices hh : ∀ x y i j, ok x i → ok y j → i ≤ j →
      valAt f g t x i = valAt f g t y j → x = y by
    intro x hx y hy e
    obtain ⟨i,pi⟩ := exists_ok x hx
    obtain ⟨j,pj⟩ := exists_ok y hy
    dsimp only at e
    rw [h.value ht pi,h.value ht pj] at e
    rcases le_total i j with b|b
    · exact hh _ _ _ _ pi pj b e
    · exact (hh _ _ _ _ pj pi b e.symm).symm
  intro x y i j p q b e
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le b
  unfold valAt at e
  rw [iterate_add_apply] at e
  have k := (h.inject ht).iterate i e
  cases n with
  | zero =>
    simp only [Nat.add_zero,iterate_zero_apply] at k
    rw [Nat.add_zero] at q
    have eq := congrArg (fun u => g (t,u)) k
    rw [h.gf t ht _ (sm (by linarith [p.low]) (by linarith [p.high])),
      h.gf t ht _ (sm (by linarith [q.low]) (by linarith [q.high]))] at eq
    exact sub_left_inj.mp eq
  | succ n =>
    have l : 9/4 < (y - ↑(i+n.succ)).re := by
      simpa using q.2.2.resolve_left (by omega)
    have eq := h.sep ht p.low p.high l q.high n k
    push_cast at eq
    rw [show y - (↑i + (↑n + 1)) + (↑n + 1) = y - ↑i by abel] at eq
    exact sub_left_inj.mp eq

private lemma est (hz : 0 ≤ z.re) :
    ‖half f g (t,z) - z‖ ≤ 50 ∧
    (half f g (t,z)).re ≥ -1/20 ∧ (1 ≤ z.re → (half f g (t,z)).re > 1/2) := by
  obtain ⟨n,e⟩ := exists_ok z hz
  cases n with
  | zero =>
    have hu : z.re < 7/2 := by simpa using e.2.1
    rw [h.core ht hz hu]
    have b := h.small t ht z (sm (by linarith) (by linarith))
    exact ⟨by linarith,by linarith [coord b],fun _ => by linarith [coord b]⟩
  | succ n =>
    rw [h.value ht e]
    obtain ⟨b,c⟩ := h.tail ht e
    exact ⟨c,by linarith,fun _ => by linarith⟩

omit ht in
private lemma identity (hz : 0 ≤ z.re) : half f g (a,z) = z := by
  have aux (y : ℂ) (hy : 2 ≤ y.re) (n : ℕ) :
      (step f g a)^[n] y = y+n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [iterate_succ_apply',ih,h.initial (by simp; exact le_add_of_le_of_nonneg hy (by positivity))]
      push_cast
      abel
  obtain ⟨n,e⟩ := exists_ok z hz
  rw [h.value h.mem e,valAt,h.base _ (sm (by linarith [e.low]) (by linarith [e.high]))]
  rcases e.2.2 with rfl|k
  · simp
  · rw [aux _ (by simp only [Complex.sub_re,Complex.natCast_re]; linarith), sub_add_cancel]

omit ht in
private lemma hc : ContinuousOn (half f g) (J ×ˢ {z : ℂ | 0 ≤ z.re}) := by
  apply continuousOn_of_locally_continuousOn
  rintro ⟨t,z⟩ ⟨_,hz⟩
  obtain ⟨n,p⟩ := exists_ok z hz
  let U := {q : ℝ × ℂ | q.2.re - (n:ℝ) < 7/2 ∧ (n = 0 ∨ 9/4 < q.2.re - n)}
  have co : Continuous (fun q : ℝ × ℂ => q.2.re - (n:ℝ)) := by fun_prop
  have ho : IsOpen U := (isOpen_lt co continuous_const).inter
    ((isOpen_const).union (isOpen_lt continuous_const co))
  let S := (J ×ˢ {z : ℂ | 0 ≤ z.re}) ∩ U
  have he (q : ℝ × ℂ) (hq : q ∈ S) : ok q.2 n := ⟨hq.1.2,hq.2⟩
  have c (m : ℕ) : ContinuousOn (fun q : ℝ × ℂ =>
      (step f g q.1)^[m] (f (q.1,q.2-n))) S := by
    induction m with
    | zero =>
      apply h.cf.comp (f := fun q : ℝ × ℂ => (q.1,q.2-n)) (by fun_prop)
      intro q hq
      exact ⟨hq.1.1,sm (by linarith [(he q hq).low]) (by linarith [(he q hq).high])⟩
    | succ m ih =>
      simp only [iterate_succ_apply']
      exact h.cont.comp (continuousOn_fst.prodMk ih) (fun _ hq => ⟨hq.1.1,mem_univ _⟩)
  exact ⟨U,ho,p.2,(c n).congr fun q hq => h.value hq.1.1 (he q hq)⟩

end Chart

private def flipMap (f : ℝ × ℂ → ℂ) (q : ℝ × ℂ) := -f (q.1,-q.2)

private lemma Chart.flip (h : Chart J a f g) : Chart J a (flipMap f) (flipMap g) := by
  have m {b : ℝ} {z : ℂ} (hz : z ∈ slab b) : -z ∈ slab b := by simpa [slab] using hz
  have mm : MapsTo (fun p : ℝ × ℂ => (p.1,-p.2)) (J ×ˢ slab 10) (J ×ˢ slab 10) :=
    fun _ hp => ⟨hp.1,m hp.2⟩
  refine ⟨h.mem,(h.cf.comp (by fun_prop) mm).neg,(h.cg.comp (by fun_prop) mm).neg,
    ?_,?_,?_,?_,?_⟩
  · intro t ht z hz
    rw [flipMap,show -f (t,-z) - z = -(f (t,-z) - -z) by abel,norm_neg]
    exact h.small _ ht _ (m hz)
  · intro t ht z hz
    rw [flipMap,show -g (t,-z) - z = -(g (t,-z) - -z) by abel,norm_neg]
    exact h.back _ ht _ (m hz)
  · intro t ht z hz
    simp only [flipMap,neg_neg,h.fg t ht _ (m hz)]
  · intro t ht z hz
    simp only [flipMap,neg_neg,h.gf t ht _ (m hz)]
  · intro z hz
    simp only [flipMap,h.base _ (m hz),neg_neg]

private lemma Chart.extend (h : Chart J a f g) (hj : IsClosed J) :
    ∃ F : ℝ × ℂ → ℂ, ContinuousOn F (J ×ˢ univ) ∧ (∀ z, F (a,z) = z) ∧
    ∀ t ∈ J, Injective (fun z => F (t,z)) ∧ (∀ z, ‖F (t,z) - z‖ ≤ 50) ∧
      ∀ z ∈ slab 1, F (t,z) = f (t,z) := by
  let F := fun p : ℝ × ℂ => if 0 ≤ p.2.re then half f g p
    else flipMap (half (flipMap f) (flipMap g)) p
  have pos (t) (z : ℂ) (hz : 0 ≤ z.re) : F (t,z) = half f g (t,z) := if_pos hz
  have neg (t) (ht : t ∈ J) (z : ℂ) (hz : z.re ≤ 0) :
      F (t,z) = -half (flipMap f) (flipMap g) (t,-z) := by
    rcases hz.eq_or_lt with e|e
    · rw [pos _ _ e.ge,h.core ht e.ge (by linarith),
        h.flip.core ht (by simp [e]) (by simp [e])]
      simp [flipMap]
    exact if_neg e.not_ge
  have center (t) (ht : t ∈ J) (z : ℂ) (hz : z ∈ slab 1) : F (t,z) = f (t,z) := by
    have b := abs_le.mp (show |z.re| ≤ 1 from hz)
    rcases le_total 0 z.re with e|e
    · rw [pos _ _ e,h.core ht e (by linarith)]
    rw [neg _ ht _ e,h.flip.core ht (by simpa using e) (by rw [Complex.neg_re]; linarith)]
    simp [flipMap]
  have cross (t) (ht : t ∈ J) (x y : ℂ) (hx : 0 ≤ x.re) (hy : y.re ≤ 0)
      (e : F (t,x) = F (t,y)) : x = y := by
    have l := h.est ht hx
    have k := h.flip.est ht (show 0 ≤ (-y).re by simpa using hy)
    have r := congrArg Complex.re e
    rw [pos t x hx,neg t ht y hy,Complex.neg_re] at r
    have x1 : x.re < 1 := lt_of_not_ge fun u => by linarith [l.2.2 u,k.2.1]
    have y1 : -1 < y.re := lt_of_not_ge fun u => by
      linarith [k.2.2 (by rw [Complex.neg_re]; linarith),l.2.1]
    rw [center t ht _ (sm (by linarith) x1.le),center t ht _ (sm y1.le (by linarith))] at e
    have eq := congrArg (fun u => g (t,u)) e
    rwa [h.gf _ ht _ (sm (by linarith) (by linarith)),
      h.gf _ ht _ (sm (by linarith) (by linarith))] at eq
  refine ⟨F,?_,?_,fun t ht => ⟨?_,?_,center t ht⟩⟩
  · let K := J ×ˢ (univ : Set ℂ)
    let U := {p : ℝ × ℂ | 0 ≤ p.2.re}
    let V := {p : ℝ × ℂ | p.2.re ≤ 0}
    have c1 : ContinuousOn F (K ∩ U) := (h.hc.mono
      (fun _ hp => ⟨hp.1.1,hp.2⟩)).congr (fun _ hp => if_pos hp.2)
    have c2 : ContinuousOn F (K ∩ V) :=
      (h.flip.hc.comp (f := fun p : ℝ × ℂ => (p.1,-p.2)) (by fun_prop)
        (show MapsTo _ (K ∩ V) _ from fun p hp =>
          ⟨hp.1.1,show 0 ≤ (-p.2).re by rw [Complex.neg_re]; exact neg_nonneg.mpr hp.2⟩)).neg.congr
        (fun _ hp => neg _ hp.1.1 _ hp.2)
    have ck : IsClosed K := hj.prod isClosed_univ
    have cu : IsClosed U := isClosed_le continuous_const (by fun_prop)
    have cv : IsClosed V := isClosed_le (by fun_prop) continuous_const
    exact (c1.union_of_isClosed c2 (ck.inter cu) (ck.inter cv)).mono fun p hp =>
      (le_total 0 p.2.re).imp (fun e => ⟨hp,e⟩) (fun e => ⟨hp,e⟩)
  · intro z
    rcases le_total 0 z.re with l|l
    · rw [pos _ _ l,h.identity l]
    rw [neg _ h.mem _ l,h.flip.identity (by simpa using l),neg_neg]
  · intro x y e
    change F (t,x) = F (t,y) at e
    rcases le_total 0 x.re with hx|hx <;> rcases le_total 0 y.re with hy|hy
    · rw [pos _ _ hx,pos _ _ hy] at e
      exact h.hi ht hx hy e
    · exact cross t ht x y hx hy e
    · exact (cross t ht y x hy hx e.symm).symm
    · rw [neg _ ht _ hx,neg _ ht _ hy,neg_inj] at e
      exact neg_injective (h.flip.hi ht (show 0 ≤ (-x).re by simpa using hx)
        (show 0 ≤ (-y).re by simpa using hy) e)
  · intro z
    rcases le_total 0 z.re with l|l
    · rw [pos _ _ l]
      exact (h.est ht l).1
    rw [neg _ ht _ l,← norm_neg,neg_sub,sub_neg_eq_add,add_comm]
    simpa only [sub_neg_eq_add] using (h.flip.est ht (show 0 ≤ (-z).re by simpa using l)).1

/- The gap factor tends to zero at the boundary. Multiplying the
displacement estimate by this factor controls joint continuity there. -/
private def scale (z : ℂ) := max 1 (1/2 + ‖z‖)
private def gap (z : ℂ) := min 1 (2*(1 - ‖z‖))
private def down (z : ℂ) := (scale z)⁻¹ • z
private def up (z : ℂ) := (gap z)⁻¹ • z

private lemma sp (z : ℂ) : 0 < scale z := lt_of_lt_of_le one_pos (le_max_left ..)
private lemma gp {z : ℂ} (hz : ‖z‖ < 1) : 0 < gap z :=
  lt_min one_pos (by linarith)

private lemma down_ball (z : ℂ) : ‖down z‖ < 1 := by
  rw [down,norm_smul,Real.norm_of_nonneg (inv_pos.mpr (sp z)).le,inv_mul_lt_iff₀ (sp z),mul_one]
  exact lt_of_lt_of_le (by linarith : ‖z‖ < 1/2 + ‖z‖) (le_max_right ..)

private lemma up_half {z : ℂ} (hz : ‖z‖ ≤ 1/2) : up z = z := by
  simp [up,gap,min_eq_left (by linarith : 1 ≤ 2*(1-‖z‖))]

private lemma down_half {z : ℂ} (hz : ‖z‖ ≤ 1/2) : down z = z := by
  rw [down,scale,max_eq_left (by linarith),inv_one,one_smul]

private lemma up_scale {z : ℂ} (hz : ‖z‖ < 1) : scale (up z) = (gap z)⁻¹ := by
  rcases le_or_gt ‖z‖ (1/2) with h|h
  · rw [up_half h,scale,max_eq_left (by linarith),gap,min_eq_left (by linarith),inv_one]
  have p := gp hz
  have e : gap z = 2*(1-‖z‖) := min_eq_right (by linarith)
  rw [scale,up,norm_smul,Real.norm_of_nonneg (inv_pos.mpr p).le]
  have eq : 1/2 + (gap z)⁻¹ * ‖z‖ = (gap z)⁻¹ := by
    field_simp
    linarith
  rw [eq,max_eq_right ((one_le_inv₀ p).mpr (min_le_left ..))]

private lemma restore {z : ℂ} (hz : ‖z‖ < 1) : down (up z) = z := by
  rw [down,up_scale hz,inv_inv,up,smul_inv_smul₀ (gp hz).ne']

private lemma down_inj : Injective down := by
  suffices e : LeftInverse up down from e.injective
  intro z
  rcases le_or_gt ‖z‖ (1/2) with h|h
  · rw [down_half h,up_half h]
  have p := sp z
  have he : scale z = 1/2 + ‖z‖ := max_eq_right (by linarith)
  have eq : 2*(1 - ‖down z‖) = (scale z)⁻¹ := by
    rw [down,norm_smul,Real.norm_of_nonneg (inv_pos.mpr p).le]
    field_simp
    linarith
  rw [up,gap,eq,min_eq_right ((inv_le_one₀ p).mpr (le_max_left ..)),inv_inv,down,
    smul_inv_smul₀ p.ne']

private lemma down_est (x y : ℂ) (h : ‖y-x‖ ≤ 50) :
    ‖down y - down x‖ ≤ (scale x)⁻¹ * 100 := by
  have h1 : |scale x - scale y| ≤ 50 := by
    have b := abs_le.mp ((abs_norm_sub_norm_le y x).trans h)
    unfold scale
    rw [abs_le]
    constructor <;> rw [max_def,max_def] <;> split_ifs <;> linarith
  have h2 : ‖(scale x - scale y) • down y‖ ≤ 50 := by
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) (down_ball y).le).trans h1
  have e : scale x • (down y - down x) = (scale x - scale y) • down y + (y-x) := by
    rw [smul_sub,sub_smul,show scale x • down x = x from smul_inv_smul₀ (sp x).ne' x,
      show scale y • down y = y from smul_inv_smul₀ (sp y).ne' y]
    abel
  rw [le_inv_mul_iff₀ (sp x),← Real.norm_of_nonneg (sp x).le,← norm_smul,e]
  exact (norm_add_le _ _).trans (by linarith)

private lemma compress {F : ℝ × ℂ → ℂ} (cf : ContinuousOn F (J ×ˢ univ))
    (fa : ∀ z, F (a,z) = z)
    (h : ∀ t ∈ J, Injective (fun z => F (t,z)) ∧ ∀ z, ‖F (t,z) - z‖ ≤ 50) :
    ∃ G : ℝ × ℂ → ℂ, ContinuousOn G (J ×ˢ univ) ∧ (∀ z, G (a,z) = z) ∧
    ∀ t ∈ J, Injective (fun z => G (t,z)) ∧ (∀ z, 1 ≤ ‖z‖ → G (t,z) = z) ∧
      ∀ z, ‖z‖ ≤ 1/2 → ‖F (t,z)‖ ≤ 1/2 → G (t,z) = F (t,z) := by
  let G := fun p : ℝ × ℂ => if ‖p.2‖ < 1 then down (F (p.1,up p.2)) else p.2
  have out (t : ℝ) (z : ℂ) (hz : 1 ≤ ‖z‖) : G (t,z) = z := if_neg hz.not_gt
  have inn (t : ℝ) (z : ℂ) (hz : ‖z‖ < 1) : G (t,z) = down (F (t,up z)) := if_pos hz
  have bound (p : ℝ × ℂ) (hp : p ∈ J ×ˢ (univ : Set ℂ)) :
      ‖G p - p.2‖ ≤ max 0 (2*(1-‖p.2‖)) * 100 := by
    rcases lt_or_ge ‖p.2‖ 1 with k|k
    · have b := down_est (up p.2) (F (p.1,up p.2)) ((h p.1 hp.1).2 _)
      rw [restore k,up_scale k,inv_inv] at b
      rw [show G p = _ from inn p.1 p.2 k]
      exact b.trans (mul_le_mul_of_nonneg_right ((min_le_right ..).trans (le_max_right ..))
        (by norm_num))
    · rw [show G p = _ from out p.1 p.2 k,sub_self,norm_zero]
      positivity
  refine ⟨G,?_,?_,fun t ht => ⟨?_,out t,?_⟩⟩
  · intro p hp
    rcases lt_or_ge ‖p.2‖ 1 with k|k
    · have cd : Continuous down :=
        ((show Continuous scale by unfold scale; fun_prop).inv₀ (fun z => (sp z).ne')).smul continuous_id
      have c := cd.comp_continuousOn (cf.comp
        (f := fun q : ℝ × ℂ => (q.1,up q.2))
        (s := (J ×ˢ univ) ∩ {q : ℝ × ℂ | ‖q.2‖ < 1})
        (fun q hq => (continuousAt_fst.prodMk
          ((((show Continuous gap by unfold gap; fun_prop).continuousAt.inv₀
            (gp hq.2).ne').smul continuousAt_id).comp continuousAt_snd)).continuousWithinAt)
        (fun _ hq => ⟨hq.1.1,mem_univ _⟩))
      have hc := c.congr (g := G) (fun q hq => inn q.1 q.2 hq.2)
      exact (hc p ⟨hp,k⟩).mono_of_mem_nhdsWithin
        (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
          ((isOpen_lt continuous_snd.norm continuous_const).mem_nhds k)))
    · have cb : Continuous (fun q : ℝ × ℂ => max 0 (2*(1-‖q.2‖)) * 100) := by fun_prop
      have hb := cb.tendsto p
      rw [max_eq_left (by linarith : 2*(1-‖p.2‖) ≤ 0),zero_mul] at hb
      have hc : Tendsto (fun q => G q - q.2) (𝓝[J ×ˢ univ] p) (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
          tendsto_const_nhds (hb.mono_left nhdsWithin_le_nhds)
          (Eventually.of_forall fun _ => norm_nonneg _)
          (eventually_mem_nhdsWithin.mono bound))
      have hh := hc.add (continuous_snd.continuousWithinAt (x := p) (s := J ×ˢ univ)).tendsto
      rw [ContinuousWithinAt,show G p = p.2 from out _ _ k]
      simpa only [sub_add_cancel,zero_add] using hh
  · intro z
    rcases lt_or_ge ‖z‖ 1 with k|k
    · rw [inn a z k,fa,restore k]
    exact out _ _ k
  · intro x y e
    change G (t,x) = G (t,y) at e
    rcases lt_or_ge ‖x‖ 1 with hx|hx <;> rcases lt_or_ge ‖y‖ 1 with hy|hy
    · rw [inn _ _ hx,inn _ _ hy] at e
      have eq := congrArg down ((h t ht).1 (down_inj e))
      rwa [restore hx,restore hy] at eq
    · rw [inn _ _ hx,out _ _ hy] at e
      exact (hy.not_gt (e ▸ down_ball _)).elim
    · rw [out _ _ hx,inn _ _ hy] at e
      exact (hx.not_gt (e.symm ▸ down_ball _)).elim
    · rwa [out _ _ hx,out _ _ hy] at e
  · intro z hz hb
    rw [inn _ _ (by linarith),up_half hz,down_half hb]

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

-- Adapted from the compactness argument in the parent reduction.
private lemma uniform_range {Y : Type} [TopologicalSpace Y] {a : ℝ} {J : Set ℝ} (hj : J ∈ 𝓝 a)
    {F : ℝ × ℂ → Y} {K : Set ℂ} {V : Set Y} (hk : IsCompact K) (hv : IsOpen V)
    (hc : ContinuousOn F (J ×ˢ K)) (ha : MapsTo (fun x => F (a,x)) K V) :
    ∀ᶠ t in 𝓝 a, MapsTo (fun x => F (t,x)) K V := by
  obtain ⟨ε,hε,hsub⟩ := nhds_basis_closedBall.mem_iff.mp hj
  have cc := hc.mono (prod_mono hsub (Subset.refl K))
  have hb := cc.preimage_isClosed_of_isClosed (isClosed_closedBall.prod hk.isClosed) hv.isClosed_compl
  have hh : {a} ×ˢ K ⊆ ((closedBall a ε ×ˢ K) ∩ F ⁻¹' Vᶜ)ᶜ := by
    rintro ⟨t,x⟩ ⟨ht,hx⟩ he
    obtain rfl : t = a := ht
    exact he.2 (ha hx)
  obtain ⟨U,W,ho,_,hu,hw,he⟩ := generalized_tube_lemma isCompact_singleton hk hb.isOpen_compl hh
  filter_upwards [ho.mem_nhds (hu (mem_singleton a)), closedBall_mem_nhds a hε] with t ht ht'
  intro x hx
  by_contra hn
  exact @he (t,x) ⟨ht,hw hx⟩ ⟨⟨ht',hx⟩,hn⟩


private def region := {z : ℂ | Real.exp (-10) ≤ ‖z‖ ∧ ‖z‖ ≤ Real.exp 10}

private lemma compact_region : IsCompact region := by
  apply (isCompact_closedBall (0 : ℂ) (Real.exp 10)).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
  exact fun _ hz => mem_closedBall_zero_iff.mpr hz.2

private lemma in_region {z : ℂ} (hz : z ∈ slab 10) : Complex.exp z ∈ region := by
  obtain ⟨l,u⟩ := abs_le.mp (show |z.re| ≤ 10 from hz)
  exact ⟨by rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr l,
    by rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr u⟩

private lemma nz {z : ℂ} (hz : z ∈ region) : z ≠ 0 :=
  norm_pos_iff.mp ((Real.exp_pos _).trans_le hz.1)

private def lifted (e : OpenPartialHomeomorph ℂ Plane) (P : ℝ × Plane → Plane)
    (q : ℝ × ℂ) :=
  q.2 + Complex.log (e.symm (P (q.1,e (Complex.exp q.2))) / Complex.exp q.2)

private structure LiftData (J : Set ℝ) (a : ℝ) (e : OpenPartialHomeomorph ℂ Plane)
    (P : ℝ × Plane → Plane) : Prop where
  cont : ContinuousOn (lifted e P) (J ×ˢ slab 10)
  small : ∀ t ∈ J, ∀ z ∈ slab 10, ‖lifted e P (t,z) - z‖ ≤ 1/20
  eq : ∀ t ∈ J, ∀ z ∈ slab 10,
    e (Complex.exp (lifted e P (t,z))) = P (t,e (Complex.exp z))
  init : ∀ z ∈ slab 10, lifted e P (a,z) = z

variable {e : OpenPartialHomeomorph ℂ Plane} {P R : ℝ × Plane → Plane}

private lemma lift_near {I : Set ℝ} (hi : I ∈ 𝓝 a)
    (hs : ∀ z, z ∈ e.source) (cp : ContinuousOn P (I ×ˢ e.target))
    (pa : ∀ x ∈ e.target, P (a,x) = x) :
    ∃ U ∈ 𝓝 a, ∀ J ⊆ U, LiftData J a e P := by
  let H := fun q : ℝ × ℂ => P (q.1,e q.2)
  have ce : Continuous e := continuous_iff_continuousAt.mpr (fun z => e.continuousAt (hs z))
  have ch : ContinuousOn H (I ×ˢ region) :=
    cp.comp (continuous_fst.prodMk (ce.comp continuous_snd)).continuousOn
      (fun p hp => ⟨hp.1,e.map_source (hs p.2)⟩)
  have ha (z : ℂ) : H (a,z) = e z := pa _ (e.map_source (hs z))
  let B := {t | t ∈ I ∧ MapsTo (fun z => H (t,z)) region e.target}
  have hb : B ∈ 𝓝 a := inter_mem hi (uniform_range hi compact_region e.open_target ch
    (fun z _ => by dsimp only; rw [ha]; exact e.map_source (hs z)))
  let L := fun q : ℝ × ℂ => e.symm (H q) / q.2
  have cl : ContinuousOn L (B ×ˢ region) :=
    (e.continuousOn_symm.comp (ch.mono (fun _ h => ⟨h.1.1,h.2⟩))
      (fun _ h => h.1.2 h.2)).div continuousOn_snd (fun _ h => nz h.2)
  have la (z : ℂ) (hz : z ∈ region) : L (a,z) = 1 := by
    unfold L
    rw [ha,e.left_inv (hs z),div_self (nz hz)]
  have nh : {w : ℂ | w ∈ Complex.slitPlane ∧ ‖Complex.log w‖ < 1/20} ∈ 𝓝 (1 : ℂ) :=
    inter_mem (Complex.isOpen_slitPlane.mem_nhds Complex.one_mem_slitPlane)
      ((continuousAt_clog Complex.one_mem_slitPlane).norm.preimage_mem_nhds
        (gt_mem_nhds (by norm_num : ‖Complex.log 1‖ < 1/20)))
  obtain ⟨V,hv,ho,hv1⟩ := _root_.mem_nhds_iff.mp nh
  have hu := uniform_range hb compact_region ho cl (fun z hz => by dsimp only; rw [la z hz]; exact hv1)
  refine ⟨_,inter_mem hb hu,fun J hj => ?_⟩
  have m : MapsTo (fun p : ℝ × ℂ => (p.1,Complex.exp p.2)) (J ×ˢ slab 10) (B ×ˢ region) :=
    fun _ hp => ⟨(hj hp.1).1,in_region hp.2⟩
  have near (t) (ht : t ∈ J) (z) (hz : z ∈ slab 10) :
      L (t,Complex.exp z) ∈ Complex.slitPlane ∧ ‖Complex.log (L (t,Complex.exp z))‖ < 1/20 :=
    hv ((hj ht).2 (in_region hz))
  refine ⟨continuousOn_snd.add ((cl.comp (by fun_prop) m).clog
    (fun p hp => (near _ hp.1 _ hp.2).1)),?_,?_,?_⟩
  · intro t ht z hz
    change ‖z + Complex.log (L (t,Complex.exp z)) - z‖ ≤ 1/20
    rw [add_sub_cancel_left]
    exact (near _ ht _ hz).2.le
  · intro t ht z hz
    change e (Complex.exp (z + Complex.log (L (t,Complex.exp z)))) = H (t,Complex.exp z)
    rw [Complex.exp_add,Complex.exp_log (Complex.slitPlane_ne_zero (near _ ht _ hz).1),
      show L (t,Complex.exp z) = e.symm (H (t,Complex.exp z)) / Complex.exp z from rfl,
      mul_div_cancel₀ _ (Complex.exp_ne_zero _),e.right_inv ((hj ht).1.2 (in_region hz))]
  · intro z hz
    change z + Complex.log (L (a,Complex.exp z)) = z
    rw [la _ (in_region hz),Complex.log_one,add_zero]

private lemma LiftData.cancel (p : LiftData J a e P) (q : LiftData J a e R)
    (hs : ∀ z, z ∈ e.source)
    (t : ℝ) (ht : t ∈ J) (inv : ∀ x ∈ e.target, R (t,P (t,x)) = x)
    (z : ℂ) (hz : z ∈ slab 9) : lifted e R (t,lifted e P (t,z)) = z := by
  have hz' : z ∈ slab 10 := (show |z.re| ≤ 9 from hz).trans (by norm_num)
  let x := lifted e P (t,z)
  let y := lifted e R (t,x)
  have hx : ‖x-z‖ ≤ 1/20 := p.small t ht z hz'
  have hx' : x ∈ slab 10 := by
    have l := abs_le.mp (show |z.re| ≤ 9 from hz)
    exact sm (by linarith [coord hx]) (by linarith [coord hx])
  have hy : ‖y-x‖ ≤ 1/20 := q.small t ht x hx'
  have eq : Complex.exp y = Complex.exp z := by
    apply e.injOn (hs _) (hs _)
    exact (q.eq t ht x hx').trans ((congrArg (fun v => R (t,v)) (p.eq t ht z hz')).trans
      (inv _ (e.map_source (hs _))))
  have hh : Complex.exp (y-z) = 1 := by
    rw [Complex.exp_sub,eq,div_self (Complex.exp_ne_zero _)]
  have b : ‖y-z‖ ≤ 1/10 := by
    rw [← dist_eq_norm]
    exact (dist_triangle y x z).trans (by rw [dist_eq_norm,dist_eq_norm]; linarith)
  have i := abs_le.mp ((Complex.abs_im_le_norm _).trans b)
  have k := Complex.log_exp (x := y-z) (by linarith [Real.pi_gt_three])
    (by linarith [Real.pi_gt_three])
  rw [hh,Complex.log_one] at k
  exact sub_eq_zero.mp k.symm

/- The exponential chart only has to contain the inner disk in a small
neighborhood of its origin. Its entire image lies inside the outer disk. -/
private lemma place (c : Plane) {s u : ℝ} (hu : 0 < u) (hs : s < u) :
    ∃ e : OpenPartialHomeomorph ℂ Plane, (∀ z, z ∈ e.source) ∧ e.target = ball c u ∧
      ∀ x ∈ closedBall c s, e.symm x ∈ Complex.slitPlane ∧
        ‖Complex.log (e.symm x)‖ ≤ 1/4 := by
  let L : ℂ ≃ₜ Plane := Complex.orthonormalBasisOneI.repr.toHomeomorph
  let b : OpenPartialHomeomorph Plane Plane := .univBall c u
  have bt : b.target = ball c u := OpenPartialHomeomorph.univBall_target c hu
  have hsub : closedBall c s ⊆ b.target := by rw [bt]; exact closedBall_subset_ball hs
  have hc : ContinuousOn (fun x => L.symm (b.symm x)) (closedBall c s) :=
    L.symm.continuous.comp_continuousOn (b.continuousOn_symm.mono hsub)
  obtain ⟨M,hM⟩ := (isCompact_closedBall c s).bddAbove_image hc.norm
  have nh : {w : ℂ | w ∈ Complex.slitPlane ∧ ‖Complex.log w‖ < 1/4} ∈ 𝓝 (1 : ℂ) :=
    inter_mem (Complex.isOpen_slitPlane.mem_nhds Complex.one_mem_slitPlane)
      ((continuousAt_clog Complex.one_mem_slitPlane).norm.preimage_mem_nhds
        (gt_mem_nhds (by norm_num : ‖Complex.log 1‖ < 1/4)))
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp nh
  obtain ⟨δ,hδ,hsmall⟩ := exists_pos_mul_lt hε M
  let k : ℂ ≃ₜ ℂ := (Homeomorph.mulRight₀ (δ : ℂ) (by exact_mod_cast hδ.ne')).trans
    (Homeomorph.addRight 1)
  let e := (k.symm.trans L).toOpenPartialHomeomorph.trans b
  refine ⟨e,fun z => ⟨mem_univ _,?_⟩,?_,?_⟩
  · change L (k.symm z) ∈ b.source
    simp [b]
  · change b.target ∩ b.symm ⁻¹' univ = ball c u
    simp [bt]
  · intro x hx
    have hle : ‖L.symm (b.symm x)‖ ≤ M := hM (mem_image_of_mem _ hx)
    have h : e.symm x ∈ ball (1 : ℂ) ε := by
      change L.symm (b.symm x) * (δ : ℂ) + 1 ∈ ball (1 : ℂ) ε
      rw [mem_ball,dist_eq_norm,add_sub_cancel_right,norm_mul,Complex.norm_real,
        Real.norm_of_nonneg hδ.le]
      exact (mul_le_mul_of_nonneg_right hle hδ.le).trans_lt hsmall
    exact ⟨(hball h).1,(hball h).2.le⟩

/- Transport an injective map supported in the unit disk. -/
open scoped Classical in
private def plug (b : OpenPartialHomeomorph ℂ Plane) (G : ℝ × ℂ → ℂ) (p : ℝ × Plane) :=
  if p.2 ∈ b.target then b (G (p.1,b.symm p.2)) else p.2

private lemma plug_in {b : OpenPartialHomeomorph ℂ Plane} {G : ℝ × ℂ → ℂ}
    {t : ℝ} {x : Plane} (hx : x ∈ b.target) : plug b G (t,x) = b (G (t,b.symm x)) :=
  if_pos hx

private lemma plug_out {b : OpenPartialHomeomorph ℂ Plane} {G : ℝ × ℂ → ℂ}
    {t : ℝ} {x : Plane} (hx : x ∉ b.target) : plug b G (t,x) = x :=
  if_neg hx

private lemma plug_ok (b : OpenPartialHomeomorph ℂ Plane)
    (hs : closedBall (0 : ℂ) 1 ⊆ b.source) {G : ℝ × ℂ → ℂ}
    (cg : ContinuousOn G (J ×ˢ univ)) (ga : ∀ z, G (a,z) = z)
    (h : ∀ t ∈ J, Injective (fun z => G (t,z)) ∧ ∀ z, 1 ≤ ‖z‖ → G (t,z) = z) :
    ContinuousOn (plug b G) (J ×ˢ univ) ∧ (∀ x, plug b G (a,x) = x) ∧
      ∀ t ∈ J, Injective (fun x => plug b G (t,x)) := by
  have hm (t) (ht : t ∈ J) {z} (hz : z ∈ b.source) : G (t,z) ∈ b.source := by
    by_contra hn
    have hh : 1 ≤ ‖G (t,z)‖ := le_of_not_gt fun e => hn (hs (mem_closedBall_zero_iff.mpr e.le))
    exact hn ((show G (t,z) = z from (h t ht).1 ((h t ht).2 _ hh)).symm ▸ hz)
  have inj (t) (ht : t ∈ J) (x y : Plane) (hx : x ∈ b.target)
      (e : plug b G (t,x) = plug b G (t,y)) : x = y := by
    rw [plug_in hx] at e
    have he := hm t ht (b.map_target hx)
    by_cases hy : y ∈ b.target
    · rw [plug_in hy] at e
      exact b.symm.injOn hx hy ((h t ht).1 (b.injOn he (hm t ht (b.map_target hy)) e))
    · rw [plug_out hy] at e
      exact (hy (e ▸ b.map_source he)).elim
  refine ⟨?_,?_,?_⟩
  · intro p hp
    by_cases hx : p.2 ∈ b.target
    · have c : ContinuousOn (fun q : ℝ × Plane => b (G (q.1,b.symm q.2))) (J ×ˢ b.target) :=
        b.continuousOn.comp (cg.comp (continuousOn_fst.prodMk
          (b.continuousOn_symm.comp continuousOn_snd (fun _ hq => hq.2))) (fun _ hq =>
            ⟨hq.1,mem_univ _⟩)) (fun _ hq => hm _ hq.1 (b.map_target hq.2))
      have d := c.congr (g := plug b G) (fun _ hq => plug_in hq.2)
      apply (d p ⟨hp.1,hx⟩).mono_of_mem_nhdsWithin
      exact inter_mem (mem_of_superset self_mem_nhdsWithin (fun _ hq => hq.1))
        (mem_nhdsWithin_of_mem_nhds (continuous_snd.continuousAt.preimage_mem_nhds
          (b.open_target.mem_nhds hx)))
    let K := b '' closedBall (0 : ℂ) 1
    have hk : IsCompact K :=
      (isCompact_closedBall _ _).image_of_continuousOn (b.continuousOn.mono hs)
    have hn : p.2 ∉ K := by
      rintro ⟨z,hz,e⟩
      exact hx (e ▸ b.map_source (hs hz))
    apply continuousWithinAt_snd.congr_of_eventuallyEq
    · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
        (continuous_snd.continuousAt.preimage_mem_nhds (hk.isClosed.isOpen_compl.mem_nhds hn))]
        with q hq he
      by_cases hq' : q.2 ∈ b.target
      · have hu : 1 ≤ ‖b.symm q.2‖ := le_of_not_gt fun e =>
          he ⟨_,mem_closedBall_zero_iff.mpr e.le,b.right_inv hq'⟩
        rw [show plug b G q = _ from plug_in (t := q.1) hq',(h _ hq.1).2 _ hu,b.right_inv hq']
      exact plug_out hq'
    exact plug_out hx
  · intro x
    by_cases hx : x ∈ b.target
    · rw [plug_in hx,ga,b.right_inv hx]
    exact plug_out hx
  · intro t ht x y he
    by_cases hx : x ∈ b.target
    · exact inj t ht x y hx he
    by_cases hy : y ∈ b.target
    · exact (inj t ht y x hy he.symm).symm
    exact (plug_out hx).symm.trans (he.trans (plug_out hy))

private lemma localized (p : LiftData J a e P) (ch : Chart J a (lifted e P) (lifted e R))
    (hs : ∀ z, z ∈ e.source) (hj : IsClosed J) :
    ∃ Q : ℝ × Plane → Plane, ContinuousOn Q (J ×ˢ univ) ∧ (∀ x, Q (a,x) = x) ∧
      ∀ t ∈ J, Injective (fun x => Q (t,x)) ∧
        (∀ x ∈ e.target, e.symm x ∈ Complex.slitPlane → ‖Complex.log (e.symm x)‖ ≤ 1/4 →
          Q (t,x) = P (t,x)) ∧ (∀ x ∉ e.target, Q (t,x) = x) := by
  obtain ⟨F,cf,fa,hf⟩ := ch.extend hj
  obtain ⟨G,cg,ga,hg⟩ := compress cf fa (fun t ht => ⟨(hf t ht).1,(hf t ht).2.1⟩)
  let b := Complex.expOpenPartialHomeomorph.trans e
  have bs : closedBall (0 : ℂ) 1 ⊆ b.source := by
    intro z hz
    have hh := abs_le.mp ((Complex.abs_im_le_norm _).trans (mem_closedBall_zero_iff.mp hz))
    exact ⟨show z.im ∈ Ioo (-π) π from ⟨by linarith [Real.pi_gt_three],
      by linarith [Real.pi_gt_three]⟩,hs _⟩
  obtain ⟨cq,qa,hq⟩ := plug_ok b bs cg ga (fun t ht => ⟨(hg t ht).1,(hg t ht).2.1⟩)
  refine ⟨_,cq,qa,fun t ht => ⟨hq t ht,?_,?_⟩⟩
  · intro x hx hy hz
    let z := Complex.log (e.symm x)
    have zn : ‖z‖ ≤ 1/4 := hz
    have he : x ∈ b.target := ⟨hx,hy⟩
    have z1 : z ∈ slab 1 := (Complex.abs_re_le_norm _).trans (by linarith)
    have z10 : z ∈ slab 10 := (Complex.abs_re_le_norm _).trans (by linarith)
    have eq : F (t,z) = lifted e P (t,z) := (hf t ht).2.2 z z1
    have hle : ‖F (t,z)‖ ≤ 1/2 := by
      rw [eq]
      linarith [norm_sub_norm_le (lifted e P (t,z)) z,p.small t ht z z10]
    rw [plug_in he]
    change e (Complex.exp (G (t,z))) = _
    rw [(hg t ht).2.2 z (by linarith) hle,eq,p.eq t ht z z10,
      show Complex.exp z = e.symm x from Complex.exp_log (Complex.slitPlane_ne_zero hy),e.right_inv hx]
  · intro x hx
    exact plug_out (b := b) fun he => hx he.1

end Strip41610
end

open Strip41610

theorem OMA.solution : OMA.R_mo_41610_c2_R1.H1 := by
  intro c r hr a I hi ha P hp cp ci pa
  let s := 3*r/4
  let u := 7*r/8
  have hu : 0 < u := by unfold u; linarith
  have hus : s < u := by unfold s u; linarith
  have hur : u < r := by unfold u; linarith
  obtain ⟨e,hs,he,hx⟩ := place c hu hus
  have hsub : e.target ⊆ closedBall c r := by
    rw [he]
    exact (ball_subset_ball hur.le).trans ball_subset_closedBall
  let F : ℝ × Plane → Plane := fun p => P p.1 p.2
  let G : ℝ × Plane → Plane := fun p => (P p.1).symm p.2
  have ga (x) (h : x ∈ e.target) : G (a,x) = x := by
    have k := (P a).left_inv (hp a ha (hsub h)).1
    rwa [pa x (hsub h)] at k
  obtain ⟨U,hU,p⟩ := lift_near (P := F) (hi.mem_nhds ha) hs
    (cp.mono (prod_mono (Subset.refl I) hsub)) (fun x h => pa x (hsub h))
  obtain ⟨V,hV,q⟩ := lift_near (P := G) (hi.mem_nhds ha) hs
    (ci.mono (prod_mono (Subset.refl I) hsub)) ga
  obtain ⟨ε,hε,hj⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem (hi.mem_nhds ha) (inter_mem hU hV))
  let J := closedBall a ε
  have hJ : J ∈ 𝓝 a := closedBall_mem_nhds _ hε
  have pf := p J (fun _ h => (hj h).2.1)
  have pg := q J (fun _ h => (hj h).2.2)
  have ch : Chart J a (lifted e F) (lifted e G) :=
    ⟨mem_of_mem_nhds hJ,pf.cont,pg.cont,pf.small,pg.small,
      fun t ht => pg.cancel pf hs t ht (fun _ h => (P t).right_inv (hp t (hj ht).1 (hsub h)).2),
      fun t ht => pf.cancel pg hs t ht (fun _ h => (P t).left_inv (hp t (hj ht).1 (hsub h)).1),
      pf.init⟩
  obtain ⟨Q,cq,qa,hq⟩ := localized pf ch hs isClosed_closedBall
  refine ⟨J,hJ,Q,cq.mono (prod_mono (Subset.refl J) (subset_univ _)),
    fun x _ => qa x,fun t ht => ⟨(hq t ht).1.injOn,?_,?_⟩⟩
  · intro x h
    have k : x ∈ closedBall c s := mem_closedBall.mpr (mem_sphere.mp h).le
    exact (hq t ht).2.1 x (by rw [he]; exact closedBall_subset_ball hus k) (hx x k).1 (hx x k).2
  · intro x h
    apply (hq t ht).2.2 x
    rw [he,mem_ball,mem_sphere.mp h]
    exact lt_irrefl _
