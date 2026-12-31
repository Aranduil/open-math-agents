import OMAStatements.S_mo_515053
import Mathlib

/-!
# Signed fifth powers with one coordinate and a linear sum prescribed

Source: https://mathoverflow.net/questions/515053.
Compare the two-fixed-coordinate inversion in withdrawn #267565.
Here s = x+y+z and only w is fixed individually. The ternary defect
has three linear factors, one for each choice of a pair.
-/

namespace OMA.R_mo_515053_R2

open Finset

private def defect (w s : ℤ) := w^5 + s^5 - 1

private def divisors (w s : ℤ) : Finset ℤ :=
  let D := (defect w s).natAbs.divisors
  D.image (fun n : ℕ => (n : ℤ)) ∪ D.image (fun n : ℕ => -(n : ℤ))

private def rt (t : ℤ) : ℤ := t.toNat.sqrt

private def disc (w s a : ℤ) := (s^2+(s-a)^2)^2 - 4*(defect w s / (5*a))

private def delta (w s a : ℤ) := rt (2*rt (disc w s a)-a^2)

private def passes (w s a : ℤ) : Prop :=
  let r := rt (disc w s a)
  let d := delta w s a
  5*a ∣ defect w s ∧ r^2 = disc w s a ∧ d^2 = 2*r-a^2 ∧ a^2 ≠ d^2 ∧ a ≠ s

private def point (w s a : ℤ) : ℤ × ℤ × ℤ :=
  ((a+delta w s a)/2, (a-delta w s a)/2, s-a)

private def valid (w s : ℤ) (t : ℤ × ℤ × ℤ) : Prop :=
  let x := t.1
  let y := t.2.1
  let z := t.2.2
  x+y+z = s ∧ x*y*z ≠ 0 ∧ w^5+x^5+y^5+z^5 = 1

/-- Determine the whole ordered half of each nonzero slice. -/
def H1 : Prop := ∀ w s : ℤ, w ≠ 0 → ∀ t : ℤ × ℤ × ℤ,
  (valid w s t ∧ t.2.1 ≤ t.1) ↔
    ∃ a ∈ divisors w s, passes w s a ∧ t = point w s a

/-- Only two integer parameters remain unbounded. -/
def H2 : Prop := ∃ w s : ℤ, 5 ∣ w ∧ w ≠ 0 ∧ (w+s) % 30 = 1 ∧
  ∃ a ∈ divisors w s, passes w s a

section Inversion

private lemma ternary (x y z : ℤ) :
    2*((x+y+z)^5 - (x^5+y^5+z^5)) =
      5*(x+y)*(x+z)*(y+z)*((x+y)^2+(x+z)^2+(y+z)^2) := by ring

private lemma ternary' (x y z : ℤ) :
    (x+y+z)^5 - (x^5+y^5+z^5) =
      5*(x+y)*((x+z)*(y+z)*(x^2+y^2+z^2+x*y+x*z+y*z)) := by ring

private lemma factor (x y z : ℤ) :
    4*((x+y+z)^5 - (x^5+y^5+z^5)) =
      5*(x+y)*(((x+y+z)^2+z^2)^2-(x^2+y^2)^2) := by ring

private lemma two_terms {w s : ℤ} (hw : w ≠ 0) (h : w^5+s^5 = 1) : s = 0 := by
  have g : StrictMono (fun t : ℤ => t^5) := (by decide : Odd 5).strictMono_pow
  have a : (-s)^5 < w^5 := by linarith
  have b : -s < w := g.lt_iff_lt.mp a
  have c : (-s+1)^5 ≤ w^5 := g.monotone (by omega)
  have d : (-s)^5 < (-s+1)^5 := g (by omega)
  have hn : (-s)^5 = -s^5 := by ring
  have e : w = -s+1 := g.injective (show w^5 = (-s+1)^5 by omega)
  have hmul : 5*w*s*((2*s-1)^2+3) = 0 := by
    subst w
    linear_combination -4*h
  have hp : 0 < (2*s-1)^2+3 := by positivity
  rcases mul_eq_zero.mp hmul with l|l
  · exact (mul_eq_zero.mp l).resolve_left (mul_ne_zero (by decide) hw)
  · omega

private lemma rt_sq {t : ℤ} (ht : 0 ≤ t) : rt (t^2) = t := by
  lift t to ℕ using ht
  unfold rt
  rw [sq,← Int.natCast_mul, Int.toNat_natCast, Nat.sqrt_eq]

private lemma mem_div {w s a : ℤ} (h : defect w s ≠ 0) (ha : a ∣ defect w s) :
    a ∈ divisors w s := by
  have hn := Nat.mem_divisors.mpr ⟨Int.natAbs_dvd_natAbs.mpr ha, Int.natAbs_ne_zero.mpr h⟩
  rcases Int.natAbs_eq a with e|e
  · exact mem_union_left _ (mem_image.mpr ⟨a.natAbs,hn,e.symm⟩)
  · exact mem_union_right _ (mem_image.mpr ⟨a.natAbs,hn,e.symm⟩)

private lemma nz {w s a : ℤ} (h : a ∈ divisors w s) : a ≠ 0 := by
  rcases mem_union.mp h with e | e <;>
    obtain ⟨n,hn,rfl⟩ := mem_image.mp e <;>
    have := Nat.pos_of_mem_divisors hn <;> omega

private lemma defect_ne {w x y z : ℤ} (hw : w ≠ 0) (hn : x*y*z ≠ 0)
    (he : w^5+x^5+y^5+z^5 = 1) : defect w (x+y+z) ≠ 0 := by
  unfold defect
  intro h
  have hs := two_terms hw (show w^5+(x+y+z)^5 = 1 by omega)
  have hx : x ≠ 0 := fun e => hn (by rw [e];ring)
  have hy : y ≠ 0 := fun e => hn (by rw [e];ring)
  have hz : z ≠ 0 := fun e => hn (by rw [e];ring)
  have hxy : x+y ≠ 0 := by omega
  have hxz : x+z ≠ 0 := by omega
  have hyz : y+z ≠ 0 := by omega
  have hp : 0 < (x+y)^2+(x+z)^2+(y+z)^2 := by positivity
  have ht := ternary x y z
  have bad := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (by decide : (5:ℤ) ≠ 0) hxy) hxz) hyz) hp.ne'
  apply bad
  linarith only [ht, h, he]

private lemma forward {w x y z : ℤ} (hw : w ≠ 0) (hn : x*y*z ≠ 0)
    (he : w^5+x^5+y^5+z^5 = 1) (hxy : y ≤ x) :
    let s := x+y+z
    let a := x+y
    a ∈ divisors w s ∧ passes w s a ∧ (x,y,z) = point w s a := by
  intro s a
  have hd : defect w s ≠ 0 := defect_ne hw hn he
  have hf : defect w s = s^5-(x^5+y^5+z^5) := by unfold defect; linarith
  have hdiv : 5*a ∣ defect w s := by
    rw [hf,ternary']
    exact dvd_mul_right _ _
  have ha := mem_div hd ((dvd_mul_left a 5).trans hdiv)
  have hdisc : disc w s a = (x^2+y^2)^2 := by
    apply mul_left_cancel₀ (mul_ne_zero (by decide : (5:ℤ) ≠ 0) (nz ha))
    have hq := Int.mul_ediv_cancel' hdiv
    have hfac : 4*defect w s = 5*a*((s^2+(s-a)^2)^2-(x^2+y^2)^2) := by
      rw [hf,show s-a=z by unfold s a;ring]
      exact factor x y z
    unfold disc
    linear_combination -hfac - 4*hq
  have hr : rt (disc w s a) = x^2+y^2 := by rw [hdisc,rt_sq (by positivity)]
  have hd' : delta w s a = x-y := by
    unfold delta
    rw [hr,show 2*(x^2+y^2)-a^2 = (x-y)^2 by unfold a;ring,rt_sq (by omega)]
  have hx : x*y ≠ 0 := fun e => hn (by rw [e,zero_mul])
  have hz : z ≠ 0 := fun e => hn (by rw [e,mul_zero])
  refine ⟨ha,⟨hdiv,?_,?_,?_,?_⟩,?_⟩
  · rw [hr,hdisc]
  · rw [hd',hr];unfold a;ring
  · rw [hd'];unfold a;intro h; apply hx;linarith
  · unfold a s;omega
  · unfold point
    rw [hd']
    unfold a s
    exact Prod.ext (by dsimp;omega) (Prod.ext (by dsimp;omega) (by dsimp;omega))

private lemma parity (t : ℤ) : t^2 % 2 = t % 2 := by
  have h := (Int.mod_modEq t 2).pow 2
  unfold Int.ModEq at h
  rcases (show t%2 = 0 ∨ t%2 = 1 by omega) with e|e <;> rw [e] at h <;> norm_num at h <;> omega

private lemma backward {w s a : ℤ} (ha : a ∈ divisors w s) (hp : passes w s a) :
    valid w s (point w s a) ∧ (point w s a).2.1 ≤ (point w s a).1 := by
  let r := rt (disc w s a)
  let d := delta w s a
  obtain ⟨hdiv,hr,hd,hneq,hsa⟩ := hp
  change r^2 = disc w s a at hr
  change d^2 = 2*r-a^2 at hd
  change a^2 ≠ d^2 at hneq
  have hpar := parity a
  have hpar' := parity d
  have hpos : 0 ≤ d := by unfold d delta rt; positivity
  let x := (a+d)/2
  let y := (a-d)/2
  let z := s-a
  have hsum : x+y = a := by unfold x y;omega
  have hdiff : x-y = d := by unfold x y;omega
  have hs : x+y+z = s := by unfold z;omega
  have hnorm : x^2+y^2 = r := by rw [← hsum,← hdiff] at hd;linarith
  have hprod : x*y ≠ 0 := by
    intro h
    apply hneq
    rw [← hsum,← hdiff]
    linarith
  have hz : z ≠ 0 := by unfold z;omega
  have hv := Int.mul_ediv_cancel' hdiv
  have e := factor x y z
  rw [hs,hsum,hnorm,hr,show z=s-a by rfl] at e
  unfold disc at e
  have eq : s^5-(x^5+y^5+z^5) = defect w s := by
    have E : 4*(s^5-(x^5+y^5+z^5)) = 4*defect w s := by linear_combination e + 4*hv
    omega
  unfold defect at eq
  have _hne := nz ha
  change ((x+y+z=s ∧ x*y*z ≠ 0 ∧ w^5+x^5+y^5+z^5=1) ∧ y ≤ x)
  exact ⟨⟨hs,mul_ne_zero hprod hz,by omega⟩,by omega⟩

theorem H1_holds : H1 := by
  rintro w s hw ⟨x,y,z⟩
  constructor
  · rintro ⟨⟨hs,hn,he⟩,hle⟩
    change x+y+z = s at hs
    subst s
    exact ⟨x+y,forward hw hn he hle⟩
  · rintro ⟨a,ha,hp,h⟩
    rw [h]
    exact backward ha hp

/-- Uniform bound on the number of triples in a slice. -/
theorem slice_bound (w s : ℤ) (hw : w ≠ 0) :
    ∃ F : Finset (ℤ × ℤ × ℤ), (∀ t, valid w s t ↔ t ∈ F) ∧
      F.card ≤ 4*(defect w s).natAbs.divisors.card := by
  classical
  let D := (divisors w s).filter (passes w s)
  let G := D.image (point w s)
  let swap := fun t : ℤ × ℤ × ℤ => (t.2.1,t.1,t.2.2)
  have hg : ∀ t, t ∈ G ↔ valid w s t ∧ t.2.1 ≤ t.1 := by
    intro t
    rw [H1_holds w s hw t]
    simp [G,D,eq_comm,and_assoc]
  have hs : ∀ t, valid w s t → valid w s (swap t) := by
    rintro ⟨x,y,z⟩ ⟨he,hne,hv⟩
    dsimp [swap,valid] at *
    rw [add_comm y x,mul_comm y x]
    exact ⟨he,hne,by linarith⟩
  refine ⟨G ∪ G.image swap,?_,?_⟩
  · rintro ⟨x,y,z⟩
    constructor
    · intro h
      rcases le_total y x with le|le
      · exact mem_union_left _ ((hg _).mpr ⟨h,le⟩)
      · exact mem_union_right _ (mem_image.mpr ⟨_,(hg _).mpr ⟨hs _ h,le⟩,rfl⟩)
    · intro h
      rcases mem_union.mp h with h|h
      · exact ((hg _).mp h).1
      · obtain ⟨t,ht,e⟩ := mem_image.mp h
        rw [← e]
        exact hs _ ((hg _).mp ht).1
  · have hd : (divisors w s).card ≤ (defect w s).natAbs.divisors.card +
        (defect w s).natAbs.divisors.card :=
      (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
    have he : G.card ≤ (divisors w s).card := card_image_le.trans (card_filter_le _ _)
    have hb : (G.image swap).card ≤ G.card := card_image_le
    exact (card_union_le _ _).trans (by omega)

private lemma mod30 (t : ℤ) : t^5 % 30 = t % 30 := by
  have h := (Int.mod_modEq t 30).pow 5
  unfold Int.ModEq at h
  rw [← h]
  have hl : 0 ≤ t%30 := by omega
  have hu : t%30 < 30 := by omega
  generalize t%30 = r at *
  interval_cases r <;> norm_num

private lemma residues (t : ℤ) (ht : ¬5 ∣ t) :
    t^5%25 = 1 ∨ t^5%25 = 7 ∨ t^5%25 = 18 ∨ t^5%25 = 24 := by
  have h := (Int.mod_modEq t 25).pow 5
  unfold Int.ModEq at h
  rw [← h]
  have hl : 0 ≤ t%25 := by omega
  have hu : t%25 < 25 := by omega
  have hn : ¬ 5 ∣ t%25 := by omega
  generalize t%25 = r at *
  interval_cases r <;> norm_num at *

private lemma two_units {a b : ℤ} (ha : ¬5 ∣ a) (hb : ¬5 ∣ b) :
    let u := (a^5+b^5)%25
    u=0 ∨ u=2 ∨ u=8 ∨ u=19 ∨ u=14 ∨ u=6 ∨ u=11 ∨ u=17 ∨ u=23 := by
  have x := residues a ha
  have y := residues b hb
  rw [Int.add_emod]
  rcases x with h|h|h|h <;> rcases y with e|e|e|e <;> norm_num [h,e]

private lemma five {w x y z : ℤ} (h : w^5+x^5+y^5+z^5=1) :
    5 ∣ w ∨ 5 ∣ x ∨ 5 ∣ y ∨ 5 ∣ z := by
  by_contra! bad
  have l := two_units bad.1 bad.2.1
  have r := two_units bad.2.2.1 bad.2.2.2
  dsimp only at l r
  have eq : ((w^5+x^5)%25+(y^5+z^5)%25)%25 = 1 := by
    rw [← Int.add_emod,← add_assoc,h]
    decide
  omega

private lemma recover {w x y z : ℤ} (hw : w ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0)
    (hz : z ≠ 0) (h5 : 5 ∣ w) (he : w^5+x^5+y^5+z^5 = 1) : H2 := by
  have h30 : (w+(x+y+z))%30 = 1 := by
    have a := mod30 w
    have b := mod30 x
    have c := mod30 y
    have d := mod30 z
    omega
  refine ⟨w,x+y+z,h5,hw,h30,?_⟩
  rcases le_total y x with h|h
  · obtain ⟨a,ha,hp,_⟩ := (H1_holds w (x+y+z) hw (x,y,z)).mp
      ⟨⟨rfl,mul_ne_zero (mul_ne_zero hx hy) hz,he⟩,h⟩
    exact ⟨a,ha,hp⟩
  · rw [add_comm x y]
    obtain ⟨a,ha,hp,_⟩ := (H1_holds w (y+x+z) hw (y,x,z)).mp
      ⟨⟨rfl,mul_ne_zero (mul_ne_zero hy hx) hz,by dsimp;linarith⟩,h⟩
    exact ⟨a,ha,hp⟩

/-- No witness is lost by restricting the first coordinate to multiples
of five and the total to 1 modulo 30. -/
theorem necessary (h : ∃ w x y z : ℤ, w^5+x^5+y^5+z^5 = 1 ∧ 1 < |w*x*y*z|) : H2 := by
  obtain ⟨w,x,y,z,he,hp⟩ := h
  have hw : w ≠ 0 := by intro e;rw [e] at hp;simp at hp
  have hx : x ≠ 0 := by intro e;rw [e] at hp;simp at hp
  have hy : y ≠ 0 := by intro e;rw [e] at hp;simp at hp
  have hz : z ≠ 0 := by intro e;rw [e] at hp;simp at hp
  rcases five he with h|h|h|h
  · exact recover hw hx hy hz h he
  · exact recover hx hw hy hz h (by linarith)
  · exact recover hy hw hx hz h (by linarith)
  · exact recover hz hw hx hy h (by linarith)

/-- An independent height bound: unless a coordinate is controlled by s,
its fourth power is controlled by the ternary defect. When w+s is fixed,
the fifth-degree terms in that defect cancel. -/
private lemma coord {w s x y z : ℤ} (hw : w ≠ 0) (hv : valid w s (x,y,z))
    (hz : 5*|s| < |z|) : |z|^4 ≤ 4*|defect w s| := by
  obtain ⟨hs,hp,he⟩ := hv
  change x+y+z=s at hs
  subst s
  change x*y*z ≠ 0 at hp
  change w^5+x^5+y^5+z^5 = 1 at he
  have hn := defect_ne hw hp he
  have hf : 2*defect w (x+y+z) =
      5*(x+y)*(x+z)*(y+z)*((x+y)^2+(x+z)^2+(y+z)^2) := by
    unfold defect
    linear_combination ternary x y z + 2*he
  have hb : x+z ≠ 0 := by
    intro h
    rw [h,mul_zero,zero_mul,zero_mul] at hf
    omega
  have hc : y+z ≠ 0 := by
    intro h
    rw [h,mul_zero,zero_mul] at hf
    omega
  have h1 : 4*|z| ≤ 5*|x+y| := by
    simp only [abs_eq_max_neg] at hz ⊢
    omega
  have h2 : 4*|z| ≤ 5*(|x+z|+|y+z|) := by
    simp only [abs_eq_max_neg] at hz ⊢
    omega
  have h3 : 2*|z| ≤ 5*(|x+z| * |y+z|) := by
    have b := Int.one_le_abs hb
    have c := Int.one_le_abs hc
    nlinarith [mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr c)]
  have h4 : 16*|z|^2 ≤ 25*((x+y)^2+(x+z)^2+(y+z)^2) := by
    have a := pow_le_pow_left₀ (by positivity) h1 2
    rw [mul_pow,mul_pow,sq_abs,sq_abs] at a
    rw [sq_abs]
    nlinarith [sq_nonneg (x+z),sq_nonneg (y+z)]
  have af := congrArg (fun t : ℤ => |t|) hf
  simp only [abs_mul,abs_of_nonneg (by positivity :
    0 ≤ (x+y)^2+(x+z)^2+(y+z)^2),abs_of_pos (by decide : (0:ℤ)<5),
    abs_of_pos (by decide : (0:ℤ)<2)] at af
  have l := mul_le_mul h1 h3 (by positivity) (by positivity)
  have p := mul_le_mul l h4 (by positivity) (by positivity)
  linarith only [af,p,abs_nonneg (defect w (x+y+z))]

theorem slice_height {w s x y z : ℤ} (hw : w ≠ 0) (h : valid w s (x,y,z)) :
    ∀ u ∈ ({x,y,z} : Finset ℤ), |u| ≤ 5*|s| ∨ |u|^4 ≤ 4*|defect w s| := by
  intro u hu
  by_cases lo : |u| ≤ 5*|s|
  · exact Or.inl lo
  right
  have hh := lt_of_not_ge lo
  simp only [mem_insert,mem_singleton] at hu
  rcases hu with rfl|rfl|rfl
  · apply coord (x := y) (y := z) hw _ hh
    simpa only [valid,add_comm,add_left_comm,add_assoc,mul_comm,mul_left_comm,mul_assoc] using h
  · apply coord (x := x) (y := z) hw _ hh
    simpa only [valid,add_comm,add_left_comm,add_assoc,mul_comm,mul_left_comm,mul_assoc] using h
  · exact coord hw h hh

end Inversion

theorem main : H1 → H2 → type_of% @OMA.S_mo_515053.main := by
  intro h1 h2
  obtain ⟨w,s,h5,hw,_,a,ha,hp⟩ := h2
  have hv := ((h1 w s hw (point w s a)).mpr ⟨a,ha,hp,rfl⟩).1
  generalize point w s a = t at hv
  obtain ⟨x,y,z⟩ := t
  change x+y+z=s ∧ x*y*z ≠ 0 ∧ w^5+x^5+y^5+z^5=1 at hv
  refine ⟨w,x,y,z,hv.2.2,?_⟩
  have hne : w*x*y*z ≠ 0 := by
    rw [mul_assoc w x y,mul_assoc w (x*y) z]
    exact mul_ne_zero hw hv.2.1
  have hd : 5 ∣ w*x*y*z := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left h5 x) y) z
  have hpos : 0 < |w*x*y*z| := abs_pos.mpr hne
  have hl : 5 ≤ |w*x*y*z| := Int.le_of_dvd hpos (by
    rcases abs_choice (w*x*y*z) with e|e
    · rwa [e]
    · rw [e];exact dvd_neg.mpr hd)
  omega

end OMA.R_mo_515053_R2
