import OMAStatements.S_mo_269278

-- Reduction mo-269278.R2
-- Source: https://mathoverflow.net/questions/269278
-- Credit: @Aranduil

namespace OMA.R_mo_269278_R2

open OMA.S_mo_269278

/-- A Diophantine problem with four homogeneous quadrics. The three
opposite pairs are the top and bottom rows of a magic square of sum 3e².
The centre has an odd positive square root. No top entry equals the centre.
We ask for seven specified squares, with no condition on the other two. -/
def H1 : Prop :=
  ∃ e a b c g h i : ℤ, 0 < e ∧ Odd e ∧
    a^2 + i^2 = 2*e^2 ∧ b^2 + h^2 = 2*e^2 ∧ c^2 + g^2 = 2*e^2 ∧
    a^2 + b^2 + c^2 = 3*e^2 ∧ a^2 ≠ e^2 ∧ b^2 ≠ e^2 ∧ c^2 ≠ e^2

/-- Invert a pair of squares reflected in 1. -/
def H2 : Prop :=
  ∀ t : ℚ, 0 < t → IsSquare (1+t) → IsSquare (1-t) →
    ∃ x : ℚ, 1 < x ∧ 2 * area x = t

/-- The two remaining entries are determined. -/
lemma complete_rows (e a b c g h i : ℤ) (ha : a^2 + i^2 = 2*e^2)
    (hb : b^2 + h^2 = 2*e^2) (hc : c^2 + g^2 = 2*e^2)
    (hrow : a^2 + b^2 + c^2 = 3*e^2) :
    ∃ d f : ℤ, d + e^2 + f = 3*e^2 ∧ g^2 + h^2 + i^2 = 3*e^2 ∧
      a^2 + d + g^2 = 3*e^2 ∧ b^2 + e^2 + h^2 = 3*e^2 ∧
      c^2 + f + i^2 = 3*e^2 ∧ a^2 + e^2 + i^2 = 3*e^2 ∧ c^2 + e^2 + g^2 = 3*e^2 := by
  refine ⟨e^2-a^2+c^2,e^2+a^2-c^2,?_⟩
  repeat' first | constructor | linarith

lemma reconstruct : H2 := by
  rintro t ht ⟨u,hu⟩ ⟨v,hv⟩
  have huv : |v| < |u| := sq_lt_sq.mp (by nlinarith)
  let a := (|u|+|v|)/2
  let b := (|u|-|v|)/2
  have ha : 0 < a := by unfold a; linarith [abs_nonneg v]
  have hb : 0 < b := by unfold b; linarith
  have hs : a^2 + b^2 = 1 := by
    unfold a b
    nlinarith [sq_abs u, sq_abs v]
  have ht' : 2*a*b = t := by
    unfold a b
    nlinarith [sq_abs u, sq_abs v]
  have hlt : a < 1 := by nlinarith [sq_pos_of_pos hb]
  let x := (1+b)/a
  have hx : 1 < x := by unfold x; rw [lt_div_iff₀ ha]; linarith
  have hd : 0 < x^2+1 := by positivity
  have ex : 2*x/(x^2+1) = a := by
    rw [div_eq_iff hd.ne']
    unfold x
    field_simp
    nlinarith
  have ey : (x^2-1)/(x^2+1) = b := by
    rw [div_eq_iff hd.ne']
    unfold x
    field_simp
    nlinarith [congrArg (fun z : ℚ => b*z) hs]
  refine ⟨x,hx,?_⟩
  calc
    _ = 2 * (2*x/(x^2+1)) * ((x^2-1)/(x^2+1)) := by unfold area; field_simp
    _ = t := by rw [ex,ey,ht']

lemma paired (x : ℚ) : IsSquare (1 + 2 * area x) ∧ IsSquare (1 - 2 * area x) := by
  have hd : 0 < x^2+1 := by positivity
  constructor
  · refine ⟨(2*x+(x^2-1))/(x^2+1),?_⟩
    unfold area
    field_simp
    ring
  · refine ⟨(2*x-(x^2-1))/(x^2+1),?_⟩
    unfold area
    field_simp
    ring

lemma from_opposites (h : H2) (e a i : ℤ) (he : 0 < e)
    (ha : a^2+i^2 = 2*e^2) (hne : a^2 ≠ e^2) :
    ∃ x : ℚ, 1 < x ∧ 0 < 2*area x ∧ 2*area x = |(a:ℚ)^2 / (e:ℚ)^2 - 1| := by
  have hp : (0:ℚ) < e := by exact_mod_cast he
  have hq : (a:ℚ)^2 + (i:ℚ)^2 = 2*(e:ℚ)^2 := by exact_mod_cast ha
  have ha' : (a:ℚ)^2 ≠ (e:ℚ)^2 := by exact_mod_cast hne
  let t := (a:ℚ)^2 / (e:ℚ)^2 - 1
  have ht : t ≠ 0 := sub_ne_zero.mpr (by rw [ne_eq,div_eq_iff (by positivity),one_mul]; exact ha')
  have u : IsSquare (1+t) := by
    refine ⟨(a:ℚ)/e,?_⟩
    unfold t
    ring
  have v : IsSquare (1-t) := by
    refine ⟨(i:ℚ)/e,?_⟩
    unfold t
    field_simp
    linarith
  have r : IsSquare (1+|t|) ∧ IsSquare (1-|t|) := by
    rcases lt_or_gt_of_ne ht with hneg|hpos
    · simpa only [abs_of_neg hneg,sub_eq_add_neg,neg_neg] using And.intro v u
    · simpa only [abs_of_pos hpos] using And.intro u v
  obtain ⟨x,hx,hxt⟩ := h _ (abs_pos.mpr ht) r.1 r.2
  exact ⟨x,hx,hxt.symm ▸ abs_pos.mpr ht,hxt⟩

lemma three_offsets (r s t : ℚ) (hr : r ≠ 0) (hs : s ≠ 0) (ht : t ≠ 0)
    (h : r+s+t = 0) :
    |r| + |s| = |t| ∨ |r| + |t| = |s| ∨ |s| + |t| = |r| := by
  rcases lt_or_gt_of_ne hr with r'|r' <;>
    rcases lt_or_gt_of_ne hs with s'|s' <;>
    rcases lt_or_gt_of_ne ht with t'|t' <;>
    simp only [abs_of_pos,abs_of_neg,r',s',t'] <;>
    first | left; linarith | right; left; linarith | right; right; linarith

theorem main : H1 → H2 → type_of% @OMA.S_mo_269278.main := by
  rintro ⟨e,a,b,c,g,h,i,he,_,ha,hb,hc,hs,na,nb,nc⟩ hrec
  obtain ⟨x,hx,px,ex⟩ := from_opposites hrec e a i he ha na
  obtain ⟨y,hy,py,ey⟩ := from_opposites hrec e b h he hb nb
  obtain ⟨z,hz,pz,ez⟩ := from_opposites hrec e c g he hc nc
  have hp : (0:ℚ) < e := by exact_mod_cast he
  have hu : (a:ℚ)^2 + (b:ℚ)^2 + (c:ℚ)^2 = 3*(e:ℚ)^2 := by exact_mod_cast hs
  have hadd :
      ((a:ℚ)^2/e^2-1) + ((b:ℚ)^2/e^2-1) + ((c:ℚ)^2/e^2-1) = 0 := by
    field_simp
    linarith
  rw [ex] at px
  rw [ey] at py
  rw [ez] at pz
  rcases three_offsets _ _ _ (abs_pos.mp px) (abs_pos.mp py) (abs_pos.mp pz) hadd with p|p|p
  · exact ⟨x,y,z,hx,hy,hz,by linarith⟩
  · exact ⟨x,z,y,hx,hz,hy,by linarith⟩
  · exact ⟨y,z,x,hy,hz,hx,by linarith⟩

lemma clear_denominators (s : Finset ℚ) :
    ∃ D : ℤ, 0 < D ∧ ∀ x ∈ s, ∃ a : ℤ, (a : ℚ) = D * x := by
  refine ⟨∏ x ∈ s, (x.den:ℤ), Finset.prod_pos (fun x _ => by exact_mod_cast x.den_pos),?_⟩
  intro x hx
  obtain ⟨k,hk⟩ := Finset.dvd_prod_of_mem (fun z : ℚ => (z.den:ℤ)) hx
  refine ⟨k*x.num,?_⟩
  have h : (0:ℚ) < x.den := by exact_mod_cast x.den_pos
  have he := (div_eq_iff h.ne').mp x.num_div_den
  rw [hk]
  push_cast
  rw [he]
  ring

lemma even_pair (a b k : ℤ) (h : a^2 + b^2 = 2*(2*k)^2) : ∃ t : ℤ, a = 2*t := by
  rcases Int.even_or_odd a with ⟨r,hr⟩|⟨r,hr⟩
  · exact ⟨r,by linarith⟩
  · have hs : ∃ j : ℤ, b^2 = 4*j ∨ b^2 = 4*j+1 := by
      rcases Int.even_or_odd b with ⟨s,hs⟩|⟨s,hs⟩
      · exact ⟨s^2,Or.inl (by rw [hs]; ring)⟩
      · exact ⟨s^2+s,Or.inr (by rw [hs]; ring)⟩
    obtain ⟨j,hj⟩ := hs
    have hu : a^2 = 4*(r^2+r)+1 := by rw [hr]; ring
    have hv : 2*(2*k)^2 = 8*k^2 := by ring
    omega

/-- At an even central root both roots in each reflected pair are even.
Strip powers of two simultaneously without losing noncentrality. -/
lemma normalize (e a b c g h i : ℤ) (he : 0 < e)
    (ha : a^2 + i^2 = 2*e^2) (hb : b^2 + h^2 = 2*e^2) (hc : c^2 + g^2 = 2*e^2)
    (hs : a^2 + b^2 + c^2 = 3*e^2) (na : a^2 ≠ e^2) (nb : b^2 ≠ e^2)
    (nc : c^2 ≠ e^2) : H1 := by
  rcases Int.even_or_odd e with ⟨k,hk⟩|hk
  · have ek : e = 2*k := by linarith
    clear hk
    subst e
    obtain ⟨a',rfl⟩ := even_pair a i k ha
    obtain ⟨b',rfl⟩ := even_pair b h k hb
    obtain ⟨c',rfl⟩ := even_pair c g k hc
    obtain ⟨g',rfl⟩ := even_pair g (2*c') k (by rw [add_comm]; exact hc)
    obtain ⟨h',rfl⟩ := even_pair h (2*b') k (by rw [add_comm]; exact hb)
    obtain ⟨i',rfl⟩ := even_pair i (2*a') k (by rw [add_comm]; exact ha)
    apply normalize k a' b' c' g' h' i' (by linarith)
    · linarith
    · linarith
    · linarith
    · linarith
    · intro e; apply na; linarith
    · intro e; apply nb; linarith
    · intro e; apply nc; linarith
  · exact ⟨e,a,b,c,g,h,i,he,hk,ha,hb,hc,hs,na,nb,nc⟩
termination_by e.natAbs
decreasing_by omega

lemma area_positive (x : ℚ) (hx : 1 < x) : 0 < area x := by
  have h : 0 < x^2-1 := by nlinarith
  have hp : 0 < x := by linarith
  unfold area
  positivity

/-- Conversely clear the six rational square roots simultaneously,
then descend to an odd central root. -/
theorem necessary (h : type_of% @OMA.S_mo_269278.main) : H1 := by
  obtain ⟨x,y,z,hx,hy,hz,hxy⟩ := h
  obtain ⟨⟨A,hA⟩,⟨I,hI⟩⟩ := paired x
  obtain ⟨⟨C,hC⟩,⟨G,hG⟩⟩ := paired y
  obtain ⟨⟨H,hH⟩,⟨B,hB⟩⟩ := paired z
  obtain ⟨D,hD,clear⟩ := clear_denominators {A,B,C,G,H,I}
  obtain ⟨a,ha⟩ := clear A (by simp)
  obtain ⟨b,hb⟩ := clear B (by simp)
  obtain ⟨c,hc⟩ := clear C (by simp)
  obtain ⟨g,hg⟩ := clear G (by simp)
  obtain ⟨j,hj⟩ := clear H (by simp)
  obtain ⟨i,hi⟩ := clear I (by simp)
  have pd : 0 < (D:ℚ)^2 := by positivity
  have scale (t r : ℚ) (n : ℤ) (hr : t = r*r) (hn : (n:ℚ) = D*r) :
      (n:ℚ)^2 = D^2*t := by rw [hn,hr]; ring
  have ea := scale _ _ _ hA ha
  have eb := scale _ _ _ hB hb
  have ec := scale _ _ _ hC hc
  have eg := scale _ _ _ hG hg
  have ej := scale _ _ _ hH hj
  have ei := scale _ _ _ hI hi
  apply normalize D a b c g j i hD
  · exact_mod_cast (show (a:ℚ)^2 + (i:ℚ)^2 = 2*(D:ℚ)^2 by linarith)
  · exact_mod_cast (show (b:ℚ)^2 + (j:ℚ)^2 = 2*(D:ℚ)^2 by linarith)
  · exact_mod_cast (show (c:ℚ)^2 + (g:ℚ)^2 = 2*(D:ℚ)^2 by linarith)
  · have eq := congrArg (fun t : ℚ => (D:ℚ)^2*t) hxy
    exact_mod_cast (show (a:ℚ)^2 + (b:ℚ)^2 + (c:ℚ)^2 = 3*(D:ℚ)^2 by linarith)
  · have : (D:ℚ)^2 < (a:ℚ)^2 := by linarith [mul_pos pd (area_positive x hx)]
    exact_mod_cast this.ne'
  · have : (b:ℚ)^2 < (D:ℚ)^2 := by linarith [mul_pos pd (area_positive z hz)]
    exact_mod_cast this.ne
  · have : (D:ℚ)^2 < (c:ℚ)^2 := by linarith [mul_pos pd (area_positive y hy)]
    exact_mod_cast this.ne'

end OMA.R_mo_269278_R2
