import OMAReductions.R_Erdos617_erdos_617_R5_H4_R1_H2_R1_H2_R1
import Mathlib

/-
Adapted under Apache-2.0 from Will Howe, Grant Huffman, Jensen Kohlmeyer, and Liam Kruer,
"The balanced colouring conjecture of Erdos and Gyarfas" (https://github.com/H0W4RD-dev/erdos-617-proof),
which builds on Robert Sneiderman's erdos-617-fixed-cases and harfe's fixed-point-theorems-lean4 (MIT).
-/

namespace Bounty
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
structure Web (V : Type) where
  link : V → V → Prop
  diag : ∀ x, link x x
  sym : ∀ {x y}, link x y → link y x
variable {G : Web V}
def Web.hit (G : Web V) (x y : V) : ℝ := if G.link x y then 1 else 0
lemma Web.on (h : G.link x y) : G.hit x y = 1 := if_pos h
lemma Web.off (h : ¬G.link x y) : G.hit x y = 0 := if_neg h
lemma Web.self (G : Web V) (x : V) : G.hit x x = 1 := Web.on (G.diag x)
lemma Web.flip (G : Web V) (x y : V) : G.hit x y = G.hit y x := by
  have a : G.link x y ↔ G.link y x := ⟨G.sym,G.sym⟩
  simp only [hit,a]
lemma Web.nn (G : Web V) (x y : V) : 0 ≤ G.hit x y := by
  unfold hit; split <;> norm_num
lemma Web.ub (G : Web V) (x y : V) : G.hit x y ≤ 1 := by
  unfold hit; split <;> norm_num
def Cap (G : Web V) (X : Finset V) (a : ℕ) :=
  ∀ I ⊆ X, (∀ x ∈ I, ∀ y ∈ I, x ≠ y → ¬G.link x y) → I.card ≤ a
def Full (G : Web V) (X : Finset V) :=
  ∀ x ∈ X, ∀ y ∈ X, G.link x y
def rect (G : Web V) (X Y : Finset V) (w v : V → ℝ) : ℝ :=
  ∑ i ∈ X, ∑ j ∈ Y, w i * v j * G.hit i j
def sq (G : Web V) (X : Finset V) (w : V → ℝ) := rect G X X w w
def load (G : Web V) (X : Finset V) (w : V → ℝ) (x : V) :=
  ∑ y ∈ X, w y * G.hit x y
def Nonneg (X : Finset V) (v : V → ℝ) := ∀ x ∈ X, 0 ≤ v x
def Positive (X : Finset V) (w : V → ℝ) := ∀ x ∈ X, 0 < w x
def normCost (X : Finset V) (w v : V → ℝ) := ∑ x ∈ X, (v x)^2 / w x
def Pal (G : Web V) (X : Finset V) (w l : V → ℝ) (δ : ℝ) :=
  ∀ v : V → ℝ, Nonneg X v → sq G X v ≤
    (1-δ) * normCost X w v + δ * (∑ x ∈ X, l x * v x)^2
def energy (G : Web V) (X : Finset V) (w : V → ℝ) (a : ℕ) :=
  sq G X w - 2 * ∑ i ∈ X, w i + a
def lengthCost (X : Finset V) (w l : V → ℝ) :=
  ∑ i ∈ X, w i * (l i-1)
structure System (G : Web V) (X : Finset V) (w l : V → ℝ) (δ : ℝ) (a : ℕ) : Prop where
  pos : Positive X w
  len : ∀ i ∈ X, 1 ≤ l i
  cap : Cap G X a
  pal : Pal G X w l δ
lemma Nonneg.mono (h : Nonneg X v) (s : Y ⊆ X) : Nonneg Y v := fun i hi => h i (s hi)
lemma Positive.mono (h : Positive X v) (s : Y ⊆ X) : Positive Y v := fun i hi => h i (s hi)
lemma Positive.nn (h : Positive X v) : Nonneg X v := fun i hi => (h i hi).le
lemma rect_load (G : Web V) (X Y : Finset V) (w v : V → ℝ) :
    rect G X Y w v = ∑ i ∈ X, w i * load G Y v i := by
  simp only [rect, load, mul_sum, mul_assoc]
lemma rect_sym (G : Web V) (X Y : Finset V) (w v : V → ℝ) :
    rect G X Y w v = rect G Y X v w := by
  unfold rect
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by rw [G.flip i j,mul_comm (w i)]
lemma rect_add (G : Web V) (X Y : Finset V) (w v t : V → ℝ) :
    rect G X Y (w+v) t = rect G X Y w t + rect G X Y v t := by
  simp only [rect_load,Pi.add_apply,add_mul,sum_add_distrib]
lemma sq_add (G : Web V) (X : Finset V) (w v : V → ℝ) :
    sq G X (w+v) = sq G X w + 2 * rect G X X w v + sq G X v := by
  unfold sq
  rw [rect_add,rect_sym G X X w (w+v),rect_sym G X X v (w+v),rect_add,rect_add,
    rect_sym G X X v w]
  ring
lemma rect_left (G : Web V) (h : Y ⊆ X) (Z : Finset V) (w v : V → ℝ) :
    rect G X Z w v = rect G (X \ Y) Z w v + rect G Y Z w v :=
  (sum_sdiff h).symm
lemma rect_right (G : Web V) (h : Y ⊆ X) (Z : Finset V) (w v : V → ℝ) :
    rect G Z X w v = rect G Z (X \ Y) w v + rect G Z Y w v := by
  rw [rect_sym,rect_left G h,rect_sym G (X\Y),rect_sym G Y]
lemma sq_split (G : Web V) (h : Y ⊆ X) (w : V → ℝ) :
    sq G X w = sq G (X\Y) w + 2 * rect G Y (X\Y) w w + sq G Y w := by
  unfold sq
  rw [rect_left G h,rect_right G h,rect_right G h,rect_sym G (X\Y) Y]
  ring
lemma rect_nn (G : Web V) (hw : Nonneg X w) (hv : Nonneg Y v) :
    0 ≤ rect G X Y w v :=
  sum_nonneg fun i hi => sum_nonneg fun j hj => mul_nonneg (mul_nonneg (hw i hi)
    (hv j hj)) (G.nn i j)
lemma sq_full (h : Full G X) (w : V → ℝ) :
    sq G X w = (∑ i ∈ X, w i)^2 := by
  rw [pow_two,sum_mul]
  refine sum_congr rfl fun i hi => ?_
  rw [mul_sum]
  exact sum_congr rfl fun j hj => by rw [Web.on (h i hi j hj),mul_one]
lemma sq_erase (G : Web V) (hx : x ∈ X) (e : w x = 0) :
    sq G (X.erase x) w = sq G X w := by
  have h := sq_split G (singleton_subset_iff.mpr hx) w
  rw [sdiff_singleton_eq_erase] at h
  simpa [sq,rect,e] using h.symm
def transferOne (x y : V) (c : ℝ) (i : V) : ℝ :=
  (if y=i then c else 0) - (if x=i then c else 0)
lemma shift_total (hx : x ∈ X) (hy : y ∈ X) (c : ℝ) (w : V → ℝ) :
    ∑ i ∈ X, transferOne x y c i * w i = c * w y - c * w x := by
  simp [transferOne,sub_mul,ite_mul,sum_sub_distrib,hx,hy]
lemma shift_rect (G : Web V) (hx : x ∈ X) (hy : y ∈ X) (c : ℝ) (v : V → ℝ) :
    rect G X X (transferOne x y c) v = c * load G X v y - c * load G X v x := by
  rw [rect_load,shift_total hx hy]
lemma shift_sq (hx : x ∈ X) (hy : y ∈ X) (link : G.link x y) (c : ℝ) :
    sq G X (transferOne x y c) = 0 := by
  unfold sq
  rw [shift_rect G hx hy]
  unfold load
  rw [shift_total hx hy,shift_total hx hy,Web.on link,Web.on (G.sym link),G.self,G.self]
  ring
lemma Cap.mono (h : Cap G X a) (sub : Y ⊆ X) : Cap G Y a :=
  fun I si => h I (si.trans sub)
theorem Cap.lower (h : Cap G X a) (nw : Nonneg X w) :
    (∑ i ∈ X, w i)^2 ≤ (a:ℝ) * sq G X w := by
  induction X using Finset.strongInductionOn generalizing w with
  | _ X ih =>
    by_cases free : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ¬G.link x y
    · have n := h X (by rfl) free
      have q : sq G X w = ∑ i ∈ X, (w i)^2 := by
        apply sum_congr rfl
        intro i hi
        rw [sum_eq_single_of_mem i hi,G.self,mul_one,pow_two]
        intro j hj ne
        rw [Web.off (free i hi j hj ne.symm),mul_zero]
      have f : (∑ i ∈ X, w i)^2 ≤ (X.card:ℝ)*∑ i ∈ X, (w i)^2 := by
        simpa using sum_mul_sq_le_sq_mul_sq X (fun _ => (1:ℝ)) w
      rw [q]
      exact f.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast n)
        (sum_nonneg fun _ _ => sq_nonneg _))
    push Not at free
    obtain ⟨i,hi,j,hj,ne,l⟩ := free
    suffices ∀ x ∈ X, ∀ y ∈ X, x ≠ y → G.link x y → load G X w y ≤ load G X w x →
        (∑ k ∈ X, w k)^2 ≤ (a:ℝ) * sq G X w by
      rcases le_total (load G X w i) (load G X w j) with a|a
      · exact this j hj i hi ne.symm (G.sym l) a
      · exact this i hi j hj ne l a
    intro x hx y hy ne l less
    let u := transferOne x y (w x)
    have e : (w+u) x = 0 := by simp [u,transferOne,ne.symm]
    have hn : Nonneg (X.erase x) (w+u) := by
      intro i h
      obtain ⟨n,a⟩ := mem_erase.mp h
      simp only [Pi.add_apply,u,transferOne,if_neg n.symm,sub_zero]
      exact add_nonneg (nw _ a) (by split; exact nw _ hx; exact le_rfl)
    have p := ih _ (erase_ssubset hx) (h.mono (erase_subset ..)) hn
    have t : ∑ i ∈ X, u i = 0 := by
      simpa [u] using shift_total hx hy (w x) (fun _ => 1)
    rw [sq_erase G hx e,sum_erase_eq_sub hx,e,sub_zero] at p
    simp only [Pi.add_apply] at p
    rw [Finset.sum_add_distrib,
      t,add_zero,sq_add,rect_sym] at p
    unfold u at p
    rw [shift_sq hx hy l,shift_rect G hx hy] at p
    exact p.trans (mul_le_mul_of_nonneg_left (by linarith only [mul_le_mul_of_nonneg_left less (nw _ hx)]) (by positivity))
namespace Arcs
lemma rect_eq_of_agree (G : Web V) {w' v' : V → ℝ} (a : ∀ i ∈ X, w i = w' i)
    (b : ∀ i ∈ Y, v i = v' i) : rect G X Y w v = rect G X Y w' v' :=
  sum_congr rfl fun i hi => sum_congr rfl fun j hj => by rw [a i hi,b j hj]
end Arcs
end
end Packet617
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type}
def missed (G : Web V) (C : Finset V) (x : V) :=
  C.filter (fun i => ¬G.link x i)
def holes (G : Web V) (C : Finset V) (w : V → ℝ) (x : V) :=
  ∑ i ∈ missed G C x, w i
variable {c : ℝ}
lemma len_nonneg (nw : Nonneg X w) (le : ∀ i ∈ X, 1 ≤ l i) : 0 ≤ lengthCost X w l :=
  sum_nonneg fun _ hi => mul_nonneg (nw _ hi) (sub_nonneg.mpr (le _ hi))
lemma holes_add (G : Web V) (C : Finset V) (w : V → ℝ) (x : V) :
    holes G C w x + load G C w x = ∑ i ∈ C, w i := by
  rw [holes,missed,sum_filter,load,← sum_add_distrib]
  exact sum_congr rfl fun i hi => by by_cases h : G.link x i <;> simp [Web.hit,h]
namespace System
variable {q z m : ℝ}
lemma energy_nn (h : System G X w l δ a) (pa : 0 < a) :
    0 ≤ energy G X w a := by
  have p : (0:ℝ) < a := by exact_mod_cast pa
  unfold energy
  apply nonneg_of_mul_nonneg_right _ p
  linarith only [h.cap.lower h.pos.nn,sq_nonneg ((∑ i ∈ X, w i)-(a:ℝ))]
lemma energy_mass (h : System G X w l δ a) (pa : 0 < a) :
    2*(∑ i ∈ X, w i) ≤ sq G X w + a := by
  have n := h.energy_nn pa
  unfold energy at n
  linarith
lemma scale (h : System G X w l δ a) (ud : δ ≤ 1)
    (pq : 0 < q) (uq : q ≤ 1) :
    System G X (fun i => q*w i) l δ a := by
  refine ⟨fun i hi => mul_pos pq (h.pos _ hi),h.len,h.cap,?_⟩
  intro v nv
  apply (h.pal _ nv).trans
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr ud)
  exact sum_le_sum fun i hi => div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos pq (h.pos _ hi))
    (mul_le_of_le_one_left (h.pos.nn _ hi) uq)
lemma clique (h : System G X w l δ 1) : Full G X := by
  intro i hi j hj
  by_contra e
  have ne : i ≠ j := by rintro rfl; exact e (G.diag _)
  have sub : ({i,j} : Finset V) ⊆ X := insert_subset_iff.mpr ⟨hi,singleton_subset_iff.mpr hj⟩
  have m := h.cap _ sub
  simp only [card_pair ne] at m
  apply (by decide : ¬(2 ≤ 1))
  apply m
  simp only [mem_insert,mem_singleton]
  rintro x (rfl|rfl) y (rfl|rfl) a
  · exact (a rfl).elim
  · exact e
  · exact mt G.sym e
  · exact (a rfl).elim
end System
end
end Packet617
end Bounty
namespace Bounty
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type}
namespace Initial
variable {K : SimpleGraph V}
def Density (G : Web V) (w : V → ℝ) (δ : ℝ) :=
  ∀ P, sq G P w ≤ (∑ i ∈ P, w i)^2 - 2*(1-δ)*((∑ i ∈ P, w i)-1)
end Initial
end
end Packet617
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type}
variable {J : Finset V} {θ A₀ : ℝ}
def Box (G : Web V) (X : Finset V) (w l : V → ℝ) (δ : ℝ) :=
  ∀ v : V → ℝ, Nonneg X v → (∀ i ∈ X, v i ≤ w i) →
    sq G X v ≤ (∑ i ∈ X, l i*v i)^2 - 2*(1-δ)*((∑ i ∈ X, l i*v i)-1)
lemma Box.mono (h : Box G X w l δ) (s : ∀ i ∈ X, v i ≤ w i) : Box G X v l δ :=
  fun f nf uf => h f nf (fun i hi => (uf i hi).trans (s _ hi))
end
end Packet617
end Bounty
namespace Bounty
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Strong
variable {c k z T Q F b : ℝ} {h s : V → ℝ}
namespace Sample
def sqFee (δ c k T E f t x u : ℝ) :=
  x*(2*((1-δ)*c-f+u-δ*E)-(1-δ+δ*k)*x-δ*(2*(c+k)+T)*t)
end Sample
end Strong
end
end Packet617
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Sharp
open Arcs
def Gap (X : Finset V) (l : V → ℝ) := ∀ i ∈ X, l i = 1 ∨ 2 ≤ l i
namespace Gap
lemma mono (g : Gap X l) (s : Y ⊆ X) : Gap Y l := fun i hi => g i (s hi)
lemma lower (g : Gap X l) (i : V) (hi : i ∈ X) : 1 ≤ l i := by rcases g i hi with h|h <;> linarith
end Gap
variable {T m d M S u b c : ℝ}
def den (δ T : ℝ) := (1-δ)^2+δ*T
def due (δ T : ℝ) := T*(2-3*δ+T)
def cut (δ T : ℝ) := δ*(1-δ+T)
lemma cutoff (pd : 0 ≤ δ) (ud : δ ≤ 1/2) (nt : 0 ≤ T) :
    0 < den δ T ∧ 0 ≤ cut δ T ∧ cut δ T ≤ den δ T := by
  have h : 0 < 1-δ := by linarith
  unfold den cut
  refine ⟨by positivity,by positivity,?_⟩
  linarith only [mul_nonneg h.le (by linarith only [ud] : 0 ≤ 1-2*δ)]
lemma identity (δ T m M b c : ℝ) (hb : b = den δ T) (hc : c = cut δ T) :
    let X := b*(m-1)-δ*due δ T
    (b*m-c*M)^2 - (1-δ)*(b^2*m-(2*b*c-c^2)*M) -
      δ*(b*(m+T)-c*(M+T))^2 =
      (1-δ)*((X+c*(T-M))^2+b*X+c^2*(T-M)) := by
  intro X
  simp only [X,hb,hc,den,due,cut]
  ring
lemma scalar (pd : 0 ≤ δ) (ud : δ ≤ 1/2) (nt : 0 ≤ T) (u : M ≤ T)
    (hb : b = den δ T) (hc : c = cut δ T)
    (test : (b*m-c*M)^2 ≤ (1-δ)*(b^2*m-(2*b*c-c^2)*M)+δ*(b*(m+T)-c*(M+T))^2) :
    den δ T * (m-1) ≤ δ * due δ T := by
  have p : 0 < 1-δ := by linarith
  have a := (cutoff pd ud nt).1
  have i := identity δ T m M b c hb hc
  dsimp only at i
  by_contra! h
  rw [← hb] at a h
  have v := mul_pos p (add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos
    (sq_nonneg (b*(m-1)-δ*due δ T + c*(T-M))) (mul_pos a (sub_pos.mpr h)))
      (mul_nonneg (sq_nonneg c) (sub_nonneg.mpr u)))
  linarith only [v,i,test]
def long (l : V → ℝ) (i : V) : ℝ := if l i = 1 then 0 else 1
def tweak (w l : V → ℝ) (b c : ℝ) (i : V) := w i * (b-c*long l i)
lemma estimate (p : Pal G X w l δ) (pw : Positive X w) (g : Gap X l)
    (cl : Full G X) (pd : 0 ≤ δ) (ud : δ ≤ 1/2)
    (mass : ∑ i ∈ X,w i = m) (len : lengthCost X w l = T) :
    den δ T * (m-1) ≤ δ * due δ T := by
  have nt : 0 ≤ T := len ▸ len_nonneg pw.nn g.lower
  let M := ∑ i ∈ X,w i * long l i
  have u : M ≤ T := by
    rw [← len]
    refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (pw.nn _ hi)
    rcases g i hi with e|e
    · simp [long,e]
    unfold long; split <;> linarith only [e]
  let b := den δ T
  let c := cut δ T
  obtain ⟨ab,nc,cb⟩ := cutoff pd ud nt
  have n : Nonneg X (tweak w l b c) := by
    intro i hi
    apply mul_nonneg (pw.nn _ hi)
    unfold long b c
    split <;> linarith only [cb,ab]
  have cost : normCost X w (tweak w l b c) = b^2*m-(2*b*c-c^2)*M := by
    unfold normCost M
    rw [← mass,mul_sum,mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun i hi => ?_
    have e := pw i hi
    unfold tweak long
    split <;> field_simp <;> ring
  have sum : ∑ i ∈ X, tweak w l b c i = b*m-c*M := by
    unfold M
    rw [← mass,mul_sum,mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by unfold tweak; ring
  have t : ∑ i ∈ X,l i*tweak w l b c i = b*(m+T)-c*(M+T) := by
    unfold M
    rw [← mass,← len,lengthCost,← sum_add_distrib,← sum_add_distrib,mul_sum,mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold tweak long
    split
    · rw [‹l i=1›]; ring
    ring
  have q := p _ n
  rw [sq_full cl,sum,cost,t] at q
  exact scalar pd ud nt u rfl rfl q
lemma line (pd : 0 ≤ δ) (ud : δ ≤ 0.06) (nt : 0 ≤ T) :
    due δ T ≤ den δ T * ((2+1.04*δ+T)*T) := by
  have h : (2-3*δ+T) ≤ den δ T * (2+1.04*δ+T) := by
    unfold den
    linarith only [mul_le_mul_of_nonneg_left ud pd,pow_nonneg pd 3,
      mul_nonneg pd (sq_nonneg T),mul_nonneg (sq_nonneg δ) nt,pd]
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right h nt).trans_eq (by ring) |>.trans' (by unfold due; exact le_of_eq (by ring))
lemma last (s : System G X w l δ 1) (g : Gap X l)
    (pd : 0 ≤ δ) (ud : δ ≤ 0.06) (len : lengthCost X w l = T) :
    (∑ i ∈ X,w i) ≤ 1+δ*((2+1.04*δ+T)*T) := by
  have nt : 0 ≤ T := len ▸ len_nonneg s.pos.nn s.len
  have a := estimate s.pal s.pos g s.clique pd (by linarith) rfl len
  apply le_of_mul_le_mul_left _ (cutoff pd (by linarith : δ ≤ 1/2) nt).1
  linarith only [a,mul_le_mul_of_nonneg_left (line pd ud nt) pd]
end Sharp
end
end Packet617
end Bounty
namespace Bounty
namespace Bits
open Finset
open scoped Classical
def word (B n : ℕ) (f : ℕ → ℕ) := ∑ i ∈ range n, B^i * f i
lemma word_succ (B n : ℕ) (f : ℕ → ℕ) :
    word B (n+1) f = f 0 + B * word B n (fun i => f (i+1)) := by
  unfold word
  rw [sum_range_succ', Nat.pow_zero, one_mul, add_comm, mul_sum]
  simp_rw [pow_succ', mul_assoc]
lemma digit {B n i : ℕ} {f : ℕ → ℕ} (hf : ∀ j < n, f j < B) (hi : i < n) :
    word B n f / B^i % B = f i := by
  induction i generalizing n f with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      rw [Nat.pow_zero, Nat.div_one, word_succ, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (hf 0 (by omega))]
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      have h := hf 0 (by omega)
      rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul, word_succ,
        Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt h, zero_add]
      exact ih (f := fun j => f (j+1)) (fun j hj => hf _ (by omega)) (by omega)
def base (b : ℕ) : ℕ := 1 <<< (b+1)
def mid (b : ℕ) : ℕ := 1 <<< b
lemma mid_pos (b : ℕ) : 0 < mid b := by
  unfold mid
  rw [Nat.shiftLeft_eq]
  positivity
lemma base_eq (b : ℕ) : base b = 2 * mid b := by
  simp [base, mid, Nat.shiftLeft_eq, pow_succ']
lemma limb {b n i : ℕ} {f : ℕ → ℕ} (hf : ∀ j < n, f j < base b) (hi : i < n) :
    (word (base b) n f).testBit ((b+1)*i+b) = true ↔ mid b ≤ f i := by
  have h := digit hf hi
  have he : 2 ^ ((b+1)*i+b) = base b ^ i * mid b := by
    simp [base, mid, Nat.shiftLeft_eq, Nat.pow_add, pow_mul]
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq, he,
    ← Nat.div_div_eq_div_mul, ← Nat.mod_mul_left_div_self, ← base_eq, h]
  have hh := hf i hi
  rw [base_eq] at hh
  constructor
  · intro hx
    by_contra! hn
    rw [Nat.div_eq_of_lt hn] at hx
    omega
  · intro hx
    apply Nat.div_eq_of_lt_le <;> omega
def mask (b n : ℕ) : ℕ :=
  mid b * (((1 <<< ((b+1)*n)) - 1) / (base b - 1))
lemma mask_eq (b n : ℕ) : mask b n = word (base b) n (fun _ => mid b) := by
  have h : 2 ≤ base b := by rw [base_eq]; have := mid_pos b; omega
  have he : 1 <<< ((b+1)*n) = base b ^ n := by
    simp [base, Nat.shiftLeft_eq, pow_mul]
  unfold mask word
  rw [he, ← Nat.geomSum_eq h, ← sum_mul, mul_comm]
def compareWords (b n p q : ℕ) : Bool :=
  let m := mask b n
  (m &&& (p + m - q)) == m
theorem compareWords_sound {b n : ℕ} {f g : ℕ → ℕ}
    (hf : ∀ j < n, f j < mid b) (hg : ∀ j < n, g j < mid b)
    (hc : compareWords b n (word (base b) n f) (word (base b) n g) = true) :
    ∀ j < n, g j ≤ f j := by
  let M := fun _ : ℕ => mid b
  let t := fun j => f j + mid b - g j
  have hm : ∀ j < n, M j < base b := by
    intro j _
    have := mid_pos b
    rw [base_eq]
    unfold M
    omega
  have ht : ∀ j < n, t j < base b := by
    intro j hj
    have := hf j hj
    rw [base_eq]
    unfold t
    omega
  have he : word (base b) n f + word (base b) n M - word (base b) n g =
      word (base b) n t := by
    apply Nat.sub_eq_of_eq_add
    unfold word
    rw [← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro j hj
    rw [← mul_add, ← mul_add]
    have := hg j (mem_range.mp hj)
    unfold M t
    congr 1
    omega
  simp only [compareWords, beq_iff_eq, mask_eq] at hc
  rw [he] at hc
  intro j hj
  have h := congrArg (fun x : ℕ => x.testBit ((b+1)*j+b)) hc
  have hh := (limb hm hj).2 le_rfl
  rw [Nat.testBit_and, hh, Bool.true_and] at h
  have hx := (limb ht hj).1 h
  have := mid_pos b
  unfold t at hx
  omega
variable {ι : Type} [Fintype ι]
def code (s e : ι → ℕ) := ∑ j, s j * e j
def mono (x : ι → ℝ) (d e : ι → ℕ) :=
  ∏ j, x j ^ e j * (1 - x j) ^ (d j - e j)
lemma code_add (s a b : ι → ℕ) : code s (a+b) = code s a + code s b := by
  simp [code, mul_add, sum_add_distrib]
lemma mono_add (x : ι → ℝ) {d e f g : ι → ℕ} (h : e ≤ d) (h' : g ≤ f) :
    mono x (d+f) (e+g) = mono x d e * mono x f g := by
  unfold mono
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro j _
  have hj : (d+f) j - (e+g) j = (d j-e j)+(f j-g j) := by
    have h₁ : e j ≤ d j := h j
    have h₂ : g j ≤ f j := h' j
    simp only [Pi.add_apply]
    omega
  rw [hj, Pi.add_apply, pow_add, pow_add]
  ring
abbrev Pair := ℕ × ℕ
def Rep (x : ι → ℝ) (s : ι → ℕ) (b : ℕ) (d : ι → ℕ) (p : Pair) (y : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (m : I → ℕ) (e : I → ι → ℕ), (∀ i, e i ≤ d) ∧
    (∑ i, m i) = p.1 ∧ (∑ i, base b ^ code s (e i) * m i) = p.2 ∧
    (∑ i, (m i : ℝ) * mono x d (e i)) = y
namespace Rep
variable {x : ι → ℝ} {s d f : ι → ℕ} {b : ℕ} {p q : Pair} {y z : ℝ}
theorem term {e : ι → ℕ} (he : e ≤ d) (t : ℕ) :
    Rep x s b d (t, base b ^ code s e * t) ((t : ℝ) * mono x d e) := by
  refine ⟨Unit, inferInstance, fun _ => t, fun _ => e, fun _ => he, ?_, ?_, ?_⟩ <;> simp
theorem zero (d : ι → ℕ) : Rep x s b d 0 0 := by
  change Rep x s b d (0,0) 0
  simpa using term (x:=x) (s:=s) (b:=b) (le_refl d) 0
theorem add (h : Rep x s b d p y) (h' : Rep x s b d q z) :
    Rep x s b d (p+q) (y+z) := by
  obtain ⟨I, hi, a, e, he, ha, hp, hy⟩ := h
  obtain ⟨J, hj, c, g, hg, hc, hq, hz⟩ := h'
  refine ⟨I ⊕ J, inferInstance, Sum.elim a c, Sum.elim e g, ?_, ?_, ?_, ?_⟩
  · rintro (i|j)
    · exact he i
    · exact hg j
  · simp [Fintype.sum_sum_type, ha, hc]
  · simp [Fintype.sum_sum_type, hp, hq]
  · simp [Fintype.sum_sum_type, hy, hz]
theorem mul (h : Rep x s b d p y) (h' : Rep x s b f q z) :
    Rep x s b (d+f) (p*q) (y*z) := by
  obtain ⟨I, hi, a, e, he, ha, hp, hy⟩ := h
  obtain ⟨J, hj, c, g, hg, hc, hq, hz⟩ := h'
  refine ⟨I × J, inferInstance, fun ij => a ij.1 * c ij.2,
    fun ij => e ij.1 + g ij.2, fun ij => add_le_add (he _) (hg _), ?_, ?_, ?_⟩
  · rw [Fintype.sum_prod_type, Prod.fst_mul, ← ha, ← hc, sum_mul_sum]
  · rw [Fintype.sum_prod_type, Prod.snd_mul, ← hp, ← hq, sum_mul_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [code_add, pow_add]
    ring
  · rw [Fintype.sum_prod_type, ← hy, ← hz, sum_mul_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [mono_add x (he i) (hg j), Nat.cast_mul]
    ring
end Rep
structure Grid (s d : ι → ℕ) (n : ℕ) : Prop where
  fits : ∀ {e}, e ≤ d → code s e < n
  inj : ∀ {e f}, e ≤ d → f ≤ d → code s e = code s f → e = f
lemma Grid.empty (s d : Fin 0 → ℕ) : Grid s d 1 := by
  constructor
  · intros
    simp [code]
  · intros
    ext i
    exact Fin.elim0 i
lemma Grid.next {m n : ℕ} {s d : Fin (m+1) → ℕ}
    (h0 : s 0 = n) (h : Grid (fun j : Fin m => s j.succ) (fun j => d j.succ) n) :
    Grid s d (n * (d 0 + 1)) := by
  let t := fun j : Fin m => s j.succ
  let cut := fun (e : Fin (m+1) → ℕ) (j : Fin m) => e j.succ
  have he : ∀ e, code s e = n * e 0 + code t (cut e) := by
    intro e
    unfold code
    rw [Fin.sum_univ_succ, h0]
  have ht : ∀ e, e ≤ d → code t (cut e) < n :=
    fun e h' => h.fits (e := cut e) (fun i => h' i.succ)
  constructor
  · intro e h'
    rw [he]
    calc
      _ < n * e 0 + n := Nat.add_lt_add_left (ht e h') _
      _ = n * (e 0 + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left n (Nat.add_le_add_right (h' 0) _)
  · intro e f he' hf' hcode
    rw [he, he] at hcode
    have hn : n > 0 := Nat.zero_lt_of_lt (ht e he')
    have heq : code t (cut e) = code t (cut f) := by
      have hp := congrArg (fun z => z % n) hcode
      rw [add_comm, add_comm (n * f 0), Nat.add_mul_mod_self_left,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ht e he'), Nat.mod_eq_of_lt (ht f hf')] at hp
      exact hp
    have hcut : cut e = cut f :=
      h.inj (fun j => he' j.succ) (fun j => hf' j.succ) heq
    rw [heq] at hcode
    funext i
    cases i using Fin.cases with
    | zero => exact Nat.mul_left_cancel hn (Nat.add_right_cancel hcode)
    | succ j => exact congrFun hcut j
def UnitBox (x : ι → ℝ) := ∀ j, 0 ≤ x j ∧ x j ≤ 1
lemma Grid.lookup {s d : ι → ℕ} {n : ℕ} {x : ι → ℝ} (h : Grid s d n)
    (hx : UnitBox x) :
    ∃ f : ℕ → ℝ, (∀ i, 0 ≤ f i) ∧ ∀ e, e ≤ d → f (code s e) = mono x d e := by
  classical
  let hits := fun i => ∃ e, e ≤ d ∧ code s e = i
  refine ⟨fun i => if ha : hits i then mono x d ha.choose else 0, ?_, ?_⟩
  · intro i
    dsimp only
    split
    · apply prod_nonneg
      intro j _
      exact mul_nonneg (pow_nonneg (hx j).1 _) (pow_nonneg (sub_nonneg.mpr (hx j).2) _)
    · exact le_rfl
  · intro e he
    have ha : hits (code s e) := ⟨e, he, rfl⟩
    dsimp only
    rw [dif_pos ha, h.inj ha.choose_spec.1 he ha.choose_spec.2]
lemma Rep.read {s d : ι → ℕ} {b n : ℕ} {x : ι → ℝ} {p : Pair} {y : ℝ}
    {f : ℕ → ℝ} (h : Rep x s b d p y) (hg : Grid s d n)
    (hf : ∀ e, e ≤ d → f (code s e) = mono x d e) :
    ∃ a : ℕ → ℕ, (∀ i, a i ≤ p.1) ∧ word (base b) n a = p.2 ∧
      (∑ j ∈ range n, (a j : ℝ) * f j) = y := by
  obtain ⟨I, hi, m, e, he, hm, hp, hy⟩ := h
  let g := fun i => code s (e i)
  have map : ∀ i ∈ (univ : Finset I), g i ∈ range n :=
    fun i _ => mem_range.mpr (hg.fits (he i))
  refine ⟨fun j => ∑ i with g i = j, m i, ?_, ?_, ?_⟩
  · intro i
    rw [← hm]
    exact sum_le_sum_of_subset (filter_subset _ _)
  · rw [← hp, ← sum_fiberwise_of_maps_to map]
    apply sum_congr rfl
    intro j _
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi'
    rw [← (mem_filter.mp hi').2]
  · rw [← hy, ← sum_fiberwise_of_maps_to map]
    apply sum_congr rfl
    intro j _
    rw [Nat.cast_sum, sum_mul]
    apply sum_congr rfl
    intro i hi'
    rw [← (mem_filter.mp hi').2]
    exact congrArg (fun t => (m i : ℝ) * t) (hf _ (he i))
def check (b n : ℕ) (p q : Pair) : Bool :=
  decide (p.1 < mid b) && decide (q.1 < mid b) && compareWords b n p.2 q.2
theorem Rep.sound {s d : ι → ℕ} {b n : ℕ} {x : ι → ℝ} {p q : Pair} {y z : ℝ}
    (h : Rep x s b d p y) (h' : Rep x s b d q z) (hg : Grid s d n)
    (hx : UnitBox x) (hc : check b n p q = true) : z ≤ y := by
  obtain ⟨f, hf, he⟩ := hg.lookup hx
  obtain ⟨a, ha, hp, hy⟩ := h.read hg he
  obtain ⟨c, hc', hq, hz⟩ := h'.read hg he
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, ← hp, ← hq] at hc
  have hj := compareWords_sound (fun i _ => (ha i).trans_lt hc.1.1)
    (fun i _ => (hc' i).trans_lt hc.1.2) hc.2
  rw [← hz, ← hy]
  exact sum_le_sum (fun j hj' => mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (hj j (mem_range.mp hj'))) (hf j))
structure Pack where
  pos : Pair
  neg : Pair
def Pack.plus (p q : Pack) : Pack := ⟨p.pos + q.pos, p.neg + q.neg⟩
def Pack.minus (p q : Pack) : Pack := ⟨p.pos + q.neg, p.neg + q.pos⟩
def Pack.times (p q : Pack) : Pack :=
  ⟨p.pos * q.pos + p.neg * q.neg, p.pos * q.neg + p.neg * q.pos⟩
def Pack.pass (b n : ℕ) (p : Pack) : Bool := check b n p.pos p.neg
def Pack.const (m : ℕ) : Pack := ⟨(m,m),0⟩
def Pack.aff (b u L H : ℕ) : Pack :=
  ⟨(L+H, L + (H <<< ((b+1)*u))),0⟩
def Valid (x : ι → ℝ) (s : ι → ℕ) (b : ℕ) (d : ι → ℕ) (p : Pack) (w : ℝ) : Prop :=
  ∃ y z, Rep x s b d p.pos y ∧ Rep x s b d p.neg z ∧ y-z=w
namespace Valid
variable {x : ι → ℝ} {s d e : ι → ℕ} {b n : ℕ} {p q : Pack} {y z : ℝ}
theorem plus (h : Valid x s b d p y) (h' : Valid x s b d q z) :
    Valid x s b d (p.plus q) (y+z) := by
  obtain ⟨u,v,hu,hv,rfl⟩ := h
  obtain ⟨w,t,hw,ht,rfl⟩ := h'
  exact ⟨_,_, hu.add hw, hv.add ht, by ring⟩
theorem minus (h : Valid x s b d p y) (h' : Valid x s b d q z) :
    Valid x s b d (p.minus q) (y-z) := by
  obtain ⟨u,v,hu,hv,rfl⟩ := h
  obtain ⟨w,t,hw,ht,rfl⟩ := h'
  exact ⟨_,_, hu.add ht, hv.add hw, by ring⟩
theorem times (h : Valid x s b d p y) (h' : Valid x s b e q z) :
    Valid x s b (d+e) (p.times q) (y*z) := by
  obtain ⟨u,v,hu,hv,rfl⟩ := h
  obtain ⟨w,t,hw,ht,rfl⟩ := h'
  exact ⟨_,_, (hu.mul hw).add (hv.mul ht), (hu.mul ht).add (hv.mul hw), by ring⟩
theorem sound (h : Valid x s b d p y) (hg : Grid s d n)
    (hx : UnitBox x) (hc : Pack.pass b n p = true) : 0 ≤ y := by
  obtain ⟨u,v,hu,hv,rfl⟩ := h
  exact sub_nonneg.mpr (hu.sound hv hg hx hc)
theorem const (m : ℕ) : Valid x s b 0 (Pack.const m) m := by
  refine ⟨m, 0, ?_, Rep.zero _, by simp⟩
  change Rep x s b 0 (m,m) _
  simpa [code, mono] using
    Rep.term (x:=x) (s:=s) (b:=b) (le_refl (0 : ι → ℕ)) m
end Valid
def unit [DecidableEq ι] (i : ι) : ι → ℕ := fun j => if i = j then 1 else 0
lemma Valid.aff [DecidableEq ι] {x : ι → ℝ} {s : ι → ℕ} {b : ℕ} (i : ι) (L H : ℕ) :
    Valid x s b (unit i) (Pack.aff b (s i) L H)
      ((L : ℝ)*(1-x i)+(H : ℝ)*x i) := by
  have ha := Rep.term (x:=x) (s:=s) (b:=b) (e:=0) (d:=unit i)
    (fun _ => Nat.zero_le _) L
  have hb := Rep.term (x:=x) (s:=s) (b:=b) (le_refl (unit i)) H
  have hl : mono x (unit i) 0 = 1-x i := by
    simp [mono, unit]
  have hh : mono x (unit i) (unit i) = x i := by
    simp [mono, unit]
  have hs : code s (unit i) = s i := by
    simp [code, unit, mul_ite]
  have hz : code s 0 = 0 := by simp [code]
  rw [hl, hz, pow_zero, one_mul] at ha
  rw [hh, hs, show base b ^ s i * H = H <<< ((b+1) * s i) by
    rw [mul_comm, Nat.shiftLeft_eq, pow_mul]; simp [base, Nat.shiftLeft_eq]] at hb
  exact ⟨_,_, ha.add hb, Rep.zero _, by ring⟩
lemma Valid.pad [DecidableEq ι] {x : ι → ℝ} {s d : ι → ℕ} {b : ℕ} {p : Pack} {y : ℝ}
    (h : Valid x s b d p y) (i : ι) :
    Valid x s b (d+unit i) (p.times (Pack.aff b (s i) 1 1)) y := by
  simpa using h.times (Valid.aff i 1 1)
end Bits
namespace Bits
open Finset
open scoped Classical
abbrev Block (n : ℕ) := Fin n → Pair
variable {n : ℕ} {x : Fin n → ℝ} {s d e : Fin n → ℕ} {p q : Pack} {y z : ℝ} {a b m r D : ℕ}
def Cert (x : Fin n → ℝ) (s : Fin n → ℕ) (b : ℕ) (d : Fin n → ℕ)
    (p : Pack) (a : ℕ) (y : ℝ) : Prop := Valid x s b d p (a*y)
theorem Cert.add (h : Cert x s b d p a y) (h' : Cert x s b e q a z) (eq : e=d) :
    Cert x s b d (p.plus q) a (y+z) := by
  subst e
  unfold Cert at *
  rw [mul_add]
  exact h.plus h'
theorem Cert.sub (h : Cert x s b d p a y) (h' : Cert x s b e q a z) (eq : e=d) :
    Cert x s b d (p.minus q) a (y-z) := by
  subst e
  unfold Cert at *
  rw [mul_sub]
  exact h.minus h'
theorem Cert.mul (h : Cert x s b d p a y) (h' : Cert x s b e q m z) :
    Cert x s b (d+e) (p.times q) (a*m) (y*z) := by
  unfold Cert at *
  rw [Nat.cast_mul, mul_mul_mul_comm]
  exact h.times h'
theorem Cert.scale (h : Cert x s b d p a y) (m : ℕ) :
    Cert x s b d (p.times (Pack.const m)) (a*m) y := by
  unfold Cert at *
  simpa [mul_right_comm] using h.times (Valid.const m)
theorem Cert.lift (h : Cert x s b d p a y) (i : Fin n) :
    Cert x s b (d + unit i) (p.times (Pack.aff b (s i) 1 1)) a y :=
  Valid.pad h i
theorem Cert.atom (m a : ℕ) (y : ℝ) (h : (a:ℝ)*y = m) :
    Cert x s b 0 (Pack.const m) a y := by
  unfold Cert
  rw [h]
  exact Valid.const _
theorem Cert.yes (h : Cert x s b d p a y) (hg : Grid s d m) (hx : UnitBox x)
    (pa : 0 < a) (ok : Pack.pass b m p = true) : 0 ≤ y :=
  nonneg_of_mul_nonneg_right (Valid.sound h hg hx ok) (by exact_mod_cast pa)
def Inside (D : ℕ) (B : Block n) (x : Fin n → ℝ) :=
  ∀ i, ((B i).1 : ℝ) ≤ D*x i ∧ D*x i ≤ (B i).2
lemma affine_unit {u v y : ℝ} (h : u ≤ y ∧ y ≤ v) :
    ∃ a : ℝ, (0 ≤ a ∧ a ≤ 1) ∧ u*(1-a)+v*a=y := by
  rcases (h.1.trans h.2).eq_or_lt with e|l
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by linarith⟩
  have p := sub_pos.mpr l
  refine ⟨(y-u)/(v-u),⟨div_nonneg (sub_nonneg.mpr h.1) p.le,
    (div_le_one p).mpr (by linarith)⟩,?_⟩
  field_simp
  ring
lemma Inside.build {B : Block n} (h : Inside D B x) (s : Fin n → ℕ) (b : ℕ) :
    ∃ t : Fin n → ℝ, UnitBox t ∧ ∀ i,
      Cert t s b (unit i) (Pack.aff b (s i) (B i).1 (B i).2) D (x i) := by
  choose t ht hw using fun i => affine_unit (h i)
  refine ⟨t,ht, fun i => ?_⟩
  unfold Cert
  rw [← hw i]
  exact Valid.aff _ _ _
inductive Tree (n : ℕ) where
  | leaf : ℕ → Tree n
  | fork : Fin n → ℕ → Tree n → Tree n → Tree n
namespace Tree
def lower (B : Block n) (i : Fin n) (m : ℕ) : Block n :=
  fun j => if j = i then ((B j).1,m) else B j
def upper (B : Block n) (i : Fin n) (m : ℕ) : Block n :=
  fun j => if j = i then (m,(B j).2) else B j
def run (f : Block n → ℕ → Bool) : Tree n → Block n → Bool
  | .leaf r, B => f B r
  | .fork i m lo hi, B => run f lo (lower B i m) && run f hi (upper B i m)
theorem good {f : Block n → ℕ → Bool} {P : (Fin n → ℝ) → Prop}
    (sound : ∀ u B r, Inside D B u → f B r = true → P u)
    (t : Tree n) {B : Block n} (hx : Inside D B x) (v : t.run f B = true) : P x := by
  induction t generalizing B with
  | leaf r => exact sound x B r hx v
  | fork i m t q ht hq =>
    have h := Bool.and_eq_true_iff.mp v
    rcases le_total ((D:ℝ)*x i) m with e|e
    · refine ht ?_ h.1
      intro j
      by_cases r : j = i
      · subst j
        simpa [lower] using And.intro (hx i).1 e
      · simpa [lower,r] using hx j
    · refine hq ?_ h.2
      intro j
      by_cases r : j = i
      · subst j
        simpa [upper] using And.intro e (hx i).2
      · simpa [upper,r] using hx j
end Tree
def Proves (n D : ℕ) (test : Block n → Bool) (P : (Fin n → ℝ) → Prop) :=
  ∀ u B, Inside D B u → test B = true → P u
end Bits
namespace Bits
open Finset
open scoped Classical
structure IntWord where
  size : ℕ
  val : ℤ
def IntWord.plus (p q : IntWord) : IntWord := ⟨p.size+q.size,p.val+q.val⟩
def IntWord.minus (p q : IntWord) : IntWord := ⟨p.size+q.size,p.val-q.val⟩
def IntWord.times (p q : IntWord) : IntWord := ⟨p.size*q.size,p.val*q.val⟩
def IntWord.const (m : ℕ) : IntWord := ⟨m,m⟩
def IntWord.aff (b u L H : ℕ) : IntWord :=
  ⟨L+H,↑(L+(H <<< ((b+1)*u)))⟩
def IntWord.bump (p : IntWord) (b u : ℕ) : IntWord :=
  ⟨p.size+p.size,p.val+(p.val <<< ((b+1)*u : ℕ))⟩
def IntWord.pass (b n : ℕ) (p : IntWord) : Bool :=
  let m := mask b n
  decide (p.size < mid b) && ((m &&& (p.val + (m:ℤ)).toNat) == m)
def Pack.compress (p : Pack) : IntWord :=
  ⟨p.pos.1+p.neg.1,(p.pos.2:ℤ)-p.neg.2⟩
lemma Pack.plus_eq (p q : Pack) :
    (p.plus q).compress=p.compress.plus q.compress := by
  simp [Pack.compress,Pack.plus,IntWord.plus]
  constructor <;> ring
lemma Pack.minus_eq (p q : Pack) :
    (p.minus q).compress=p.compress.minus q.compress := by
  simp [Pack.compress,Pack.minus,IntWord.minus]
  constructor <;> ring
lemma Pack.times_eq (p q : Pack) :
    (p.times q).compress=p.compress.times q.compress := by
  simp [Pack.compress,Pack.times,IntWord.times]
  constructor <;> ring
lemma Pack.const_eq (m : ℕ) : (Pack.const m).compress=IntWord.const m := by
  simp [Pack.compress,Pack.const,IntWord.const]
lemma Pack.aff_eq (b u L H : ℕ) :
    (Pack.aff b u L H).compress=IntWord.aff b u L H := by
  simp [Pack.compress,Pack.aff,IntWord.aff]
lemma Pack.bump_eq (p : Pack) (b u : ℕ) :
    (p.times (Pack.aff b u 1 1)).compress=p.compress.bump b u := by
  rw [Pack.times_eq,Pack.aff_eq]
  simp [IntWord.times,IntWord.aff,IntWord.bump,Int.shiftLeft_eq,Nat.shiftLeft_eq]
  constructor <;> ring
lemma Pack.passed {b n : ℕ} {p : Pack} (h : IntWord.pass b n p.compress) :
    Pack.pass b n p := by
  have w : ((p.pos.2:ℤ)-p.neg.2+mask b n).toNat=p.pos.2+mask b n-p.neg.2 := by omega
  simp only [Pack.compress,IntWord.pass,Bool.and_eq_true,w] at h
  have hh : p.pos.1+p.neg.1 < mid b := of_decide_eq_true h.1
  simp only [Pack.pass,check,compareWords,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨by omega,by omega⟩,h.2⟩
variable {n : ℕ} {x : Fin n → ℝ} {s d e : Fin n → ℕ} {p q : IntWord} {y z : ℝ} {a b m r D : ℕ}
def QR (x : Fin n → ℝ) (s : Fin n → ℕ) (b : ℕ) (d : Fin n → ℕ)
    (p : IntWord) (a : ℕ) (y : ℝ) : Prop := ∃ u : Pack, Cert x s b d u a y ∧ u.compress=p
theorem QR.add (h : QR x s b d p a y) (h' : QR x s b e q a z) (eq : e=d) :
    QR x s b d (p.plus q) a (y+z) := by
  obtain ⟨u,h,rfl⟩ := h
  obtain ⟨v,h',rfl⟩ := h'
  exact ⟨_,h.add h' eq,u.plus_eq v⟩
theorem QR.sub (h : QR x s b d p a y) (h' : QR x s b e q a z) (eq : e=d) :
    QR x s b d (p.minus q) a (y-z) := by
  obtain ⟨u,h,rfl⟩ := h
  obtain ⟨v,h',rfl⟩ := h'
  exact ⟨_,h.sub h' eq,u.minus_eq v⟩
theorem QR.mul (h : QR x s b d p a y) (h' : QR x s b e q m z) :
    QR x s b (d+e) (p.times q) (a*m) (y*z) := by
  obtain ⟨u,h,rfl⟩ := h
  obtain ⟨v,h',rfl⟩ := h'
  exact ⟨_,h.mul h',u.times_eq v⟩
theorem QR.scale (h : QR x s b d p a y) (m : ℕ) :
    QR x s b d (p.times (IntWord.const m)) (a*m) y := by
  obtain ⟨u,h,rfl⟩ := h
  exact ⟨_,h.scale m,by rw [Pack.times_eq,Pack.const_eq]⟩
theorem QR.lift (h : QR x s b d p a y) (i : Fin n) :
    QR x s b (d + unit i) (p.bump b (s i)) a y := by
  obtain ⟨u,h,rfl⟩ := h
  exact ⟨_,h.lift i,u.bump_eq b (s i)⟩
theorem QR.atom (m a : ℕ) (y : ℝ) (h : (a:ℝ)*y = m) :
    QR x s b 0 (IntWord.const m) a y := ⟨_,Cert.atom m a y h,Pack.const_eq m⟩
theorem QR.yes (h : QR x s b d p a y) (hg : Grid s d m) (hx : UnitBox x)
    (pa : 0 < a) (ok : IntWord.pass b m p = true) : 0 ≤ y := by
  obtain ⟨u,h,rfl⟩ := h
  exact h.yes hg hx pa (Pack.passed ok)
lemma Inside.compressed {B : Block n} (h : Inside D B x) (s : Fin n → ℕ) (b : ℕ) :
    ∃ t : Fin n → ℝ, UnitBox t ∧ ∀ i,
      QR t s b (unit i) (IntWord.aff b (s i) (B i).1 (B i).2) D (x i) := by
  obtain ⟨t,ht,v⟩ := h.build s b
  exact ⟨t,ht,fun i => ⟨_,v i,Pack.aff_eq ..⟩⟩
end Bits
end Bounty
namespace Bounty
namespace Bits
def readTree {n : ℕ} [NeZero n] : ℕ → ℕ → Tree n
  | 0, x => .leaf (Nat.shiftRight x 4)
  | h+1, x =>
    let i := Nat.land x 15
    bif Nat.beq i 0 then .leaf (Nat.shiftRight x 4) else
      let m := Nat.land (Nat.shiftRight x 4) 0xffffff
      let k := Nat.land (Nat.shiftRight x 28) 0xffff
      let t := Nat.shiftRight x 44
      .fork (Fin.ofNat n (i-1)) m
        (readTree h (Nat.land t (Nat.sub (Nat.shiftLeft 1 k) 1)))
        (readTree h (Nat.shiftRight t k))
end Bits
end Bounty
namespace Bounty
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Iris
open Arcs
variable {N : SimpleGraph V} {n : ℕ}
def bare (w l : V → ℝ) (i : V) := w i * max 0 (2-l i)
def Bound (G : Web V) (X : Finset V) (w l : V → ℝ) (δ : ℝ) :=
  ∀ C ⊆ X, Full G C → ∑ i ∈ C,bare w l i ≤ 1-δ
namespace Bound
variable (h : Bound G X w l δ)
include h
lemma shrink (s : Y ⊆ X) (u : ∀ i ∈ Y,v i ≤ w i) : Bound G Y v l δ := by
  intro C e c
  exact (sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (u i (e hi))
    (le_max_left 0 (2-l i))).trans (h C (e.trans s) c)
end Bound
end Iris
end
end Packet617
end Bounty
namespace Bounty
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Glacier
open Arcs
variable {z d T : ℝ}
lemma cut_weights {m : ℝ} (h : System G X w l δ a) (pa : 0 < a) (box : Box G X w l δ) (ud : δ ≤ 1)
    (lb : (a:ℝ) ≤ m) (ub : m ≤ ∑ i ∈ X, w i) :
    ∃ v, System G X v l δ a ∧ Box G X v l δ ∧ (∑ i ∈ X, v i) = m ∧
      energy G X v a ≤ energy G X w a ∧ lengthCost X v l ≤ lengthCost X w l ∧
      (∀ i ∈ X,v i ≤ w i) := by
  have pm : 0 < m := lt_of_lt_of_le (by exact_mod_cast pa) lb
  let q := m / ∑ i ∈ X, w i
  have pt := pm.trans_le ub
  have pq : 0 < q := div_pos pm pt
  have uq : q ≤ 1 := (div_le_one pt).mpr ub
  let v := fun i => q*w i
  have hh := h.scale ud pq uq
  have e : ∑ i ∈ X, v i = m := by unfold v; rw [← mul_sum]; exact div_mul_cancel₀ _ pt.ne'
  refine ⟨v,hh,box.mono (fun i hi => mul_le_of_le_one_left (h.pos.nn _ hi) uq),e,?_,?_,fun i hi => mul_le_of_le_one_left (h.pos.nn _ hi) uq⟩
  · have u : sq G X v = q^2*sq G X w := by
      simp only [sq,rect,mul_sum]
      refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
      unfold v; ring
    have g := hh.energy_mass pa
    change 2*(∑ i ∈ X, v i) ≤ sq G X v + a at g
    rw [e,u] at g
    have j : (∑ i ∈ X, w i) ≤ sq G X w := by linarith only [h.energy_mass pa,lb,ub]
    have eq : q*(∑ i ∈ X, w i) = m := div_mul_cancel₀ _ pt.ne'
    have b : (∑ i ∈ X, w i) ≤ q*sq G X w := by
      apply le_of_mul_le_mul_left _ pq
      linarith only [g,lb,eq]
    rw [energy,energy,u,e]
    linarith only [eq,mul_le_mul_of_nonneg_left j (sub_nonneg.mpr uq),
      mul_le_mul_of_nonneg_left b (sub_nonneg.mpr uq)]
  · apply sum_le_sum
    intro i hi
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (h.pos.nn i hi) uq)
      (sub_nonneg.mpr (h.len _ hi))
def value (G : Web V) (X : Finset V) (w : V → ℝ) (a : ℕ) :=
  energy G X w a + ((∑ i ∈ X,w i)-(a:ℝ))
end Glacier
end
end Packet617
end Bounty
namespace Bounty
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Cutset
variable {u v z p q r a b c : ℝ}
section
variable {s t : ℝ}
structure Gauge (r p : ℝ) : Prop where
  np : 0 ≤ p
  top : r ≤ 1/4
  last : 2*r*(1+2*p)^2 ≤ (4*p)^2
  cubic : ∃ w : ℝ, 0 ≤ w ∧ r*(1+p) ≤ 3*w^2 ∧ 2*w^3 ≤ p*r
lemma Gauge.first (g : Gauge r p) (nv : 0 ≤ v) : 0 ≤ v^3-r*(1+p)*v+p*r := by
  obtain ⟨w,nw,lo,hi⟩ := g.cubic
  linarith only [mul_nonneg (sq_nonneg (v-w)) (add_nonneg nv (by linarith only [nw] : 0 ≤ 2*w)),
    mul_le_mul_of_nonneg_right lo nv,hi]
lemma Gauge.second (g : Gauge r p) (nv : 0 < v) (nz : 0 < z)
    (h : z^2+v^2 ≤ r) : z*v ≤ p*(z+v-2*z*v) := by
  have np := g.np
  have b : (z+v)^2 ≤ 2*r := by linarith only [h,sq_nonneg (v-z)]
  have u : (z+v)*(1+2*p) ≤ 4*p := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_right b (sq_nonneg _)).trans g.last
  linarith only [mul_le_mul_of_nonneg_left u (add_nonneg nz.le nv.le),
    mul_nonneg (sq_nonneg (v-z)) (by positivity : 0 ≤ 1+2*p)]
lemma Gauge.localBound (g : Gauge r p) (pu : 0 < u) (pv : 0 < v)
    (va : v ≤ a) (au : a+u ≤ 1)
    (h : u*(1-a)+v^2 ≤ r) : u*v ≤ p*(a*v+u*(1-v)) := by
  have np := g.np
  have pa := pv.trans_le va
  have l : u ≤ 1-a := by linarith only [au]
  have k := mul_le_mul_of_nonneg_left l pu.le
  have vu : v ≤ 1/2 := by nlinarith only [h,k,g.top,sq_nonneg u]
  rcases le_or_gt (a+v) 1 with av|av
  · have q : 0 < r-v^2 := by linarith only [h,mul_pos pu (pu.trans_le l)]
    have j : u*(v*(1-v)) ≤ a*(r-v^2) := by
      linarith only [mul_le_mul_of_nonneg_left h pa.le,mul_nonneg pu.le
        (mul_nonneg (sub_nonneg.mpr va) (sub_nonneg.mpr av))]
    apply le_of_mul_le_mul_left _ q
    linarith only [mul_le_mul_of_nonneg_left j (mul_nonneg np pv.le),
      mul_nonneg pu.le (g.first pv.le)]
  let y := Real.sqrt (u*(1-a))
  have e : y^2 = u*(1-a) := Real.sq_sqrt (mul_nonneg pu.le (pu.le.trans l))
  have ny : 0 ≤ y := Real.sqrt_nonneg _
  have uy : u ≤ y := le_of_sq_le_sq (by linarith only [k,e]) ny
  have yb : y ≤ 1-a := le_of_sq_le_sq (by
    linarith only [e,mul_le_mul_of_nonneg_right l (pu.le.trans l)]) (pu.le.trans l)
  have ym : 0 ≤ a*y-u+u*y := by
    linarith only [mul_nonneg (sub_nonneg.mpr uy)
      (show 0 ≤ a-y by linarith only [yb,vu,av]),e]
  have d := g.second pv (pu.trans_le uy) (by linarith only [e,h])
  apply le_of_mul_le_mul_left _ (pu.trans_le uy)
  linarith only [mul_le_mul_of_nonneg_left d pu.le,mul_nonneg (mul_nonneg np pv.le) ym]
lemma Gauge.ordered (g : Gauge r p) (pu : 0 < u) (pv : 0 < v)
    (uv : u ≤ v) (us : u+s ≤ 1) (vt : v+t ≤ 1)
    (st : 1 ≤ s+t) (h : u*(1-s)+v*(1-t) ≤ r) :
    u*v ≤ p*(s*v+t*u) := by
  let a := s-(1-v-t)*(u/v)
  have e : a*v = s*v-(1-v-t)*u := by unfold a; field_simp
  have t1 : 0 ≤ 1-v-t := by linarith only [vt]
  have sa : a ≤ s := sub_le_self _ (mul_nonneg t1 (div_nonneg pu.le pv.le))
  have va : v ≤ a := by
    apply le_of_mul_le_mul_right _ pv
    linarith only [e,mul_nonneg t1 (sub_nonneg.mpr uv),mul_le_mul_of_nonneg_right st pv.le]
  have h₁ : u*(1-a)+v^2 ≤ r := by
    linarith only [h, mul_le_mul_of_nonneg_left (sub_nonneg.mpr uv) (sub_nonneg.mpr sa), e,mul_nonneg t1 (sub_nonneg.mpr uv)]
  have i := g.localBound pu pv va (by linarith only [sa,us]) h₁
  rw [show a*v+u*(1-v) = s*v+t*u by linarith only [e]] at i
  exact i
lemma Gauge.pair (g : Gauge r p) (pb : 0 < b) (pu : 0 < u) (pv : 0 < v)
    (us : u+s ≤ b) (vt : v+t ≤ b) (st : b ≤ s+t)
    (h : u*(b-s)+v*(b-t) ≤ r*b^2) :
    u*v ≤ p*(s*v+t*u) := by
  have u₀ : u/b+s/b ≤ 1 := by rw [← add_div]; exact (div_le_one pb).mpr us
  have v₀ : v/b+t/b ≤ 1 := by rw [← add_div]; exact (div_le_one pb).mpr vt
  have q₀ : 1 ≤ s/b+t/b := by rw [← add_div]; exact (one_le_div pb).mpr st
  have h₀ : u/b*(1-s/b)+v/b*(1-t/b) ≤ r := by
    field_simp
    linarith only [h]
  have k : u/b*(v/b) ≤ p*(s/b*(v/b)+t/b*(u/b)) := by
    rcases le_total (u/b) (v/b) with m|m
    · exact g.ordered (div_pos pu pb) (div_pos pv pb) m u₀ v₀ q₀ h₀
    rw [mul_comm (u/b),add_comm]
    exact g.ordered (div_pos pv pb) (div_pos pu pb) m v₀ u₀
      (by rw [add_comm];exact q₀) (by rw [add_comm];exact h₀)
  field_simp at k
  linarith only [k]
end
variable {x y i j : V}
def gap (G : Web V) (A B : Finset V) (w : V → ℝ) := ∑ i ∈ A, w i * holes G B w i
lemma gap_id (G : Web V) (A B : Finset V) (w : V → ℝ) :
    gap G A B w + rect G A B w w = (∑ i ∈ A,w i)*(∑ j ∈ B,w j) := by
  rw [gap,rect_load,← sum_add_distrib,sum_mul]
  exact sum_congr rfl fun i _ => by rw [← mul_add,holes_add]
lemma gap_sym (G : Web V) (A B : Finset V) (w : V → ℝ) :
    gap G A B w = gap G B A w := by
  have u := gap_id G A B w
  rw [rect_sym,mul_comm] at u
  exact add_right_cancel (u.trans (gap_id G B A w).symm)
lemma gap_full (h : Full G A) (s : B ⊆ A) (t : C ⊆ A) : gap G B C w = 0 := by
  unfold gap
  exact sum_eq_zero fun i hi => by
    rw [holes,show missed G C i = ∅ from eq_empty_of_forall_notMem fun j hj =>
      (mem_filter.mp hj).2 (h _ (s hi) _ (t (mem_filter.mp hj).1)),sum_empty,mul_zero]
lemma miss_full (h : Cap G X 2) (hx : x ∈ X) (s : A ⊆ X) :
    Full G (missed G A x) := by
  intro i hi j hj
  obtain ⟨ai,ni⟩ := mem_filter.mp hi
  obtain ⟨aj,nj⟩ := mem_filter.mp hj
  by_contra n
  have xi : x ≠ i := fun f => ni (f ▸ G.diag _)
  have xj : x ≠ j := fun f => nj (f ▸ G.diag _)
  have ij : i ≠ j := fun f => n (f ▸ G.diag _)
  have b := h {x,i,j} (by
    intro p hp; simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl;exact hx;exact s ai;exact s aj)
    (by
      simp only [mem_insert,mem_singleton]
      rintro p (rfl|rfl|rfl) q (rfl|rfl|rfl) ne link
      all_goals first | exact ne rfl | exact ni link | exact nj link | exact n link |
        exact ni (G.sym link) | exact nj (G.sym link) | exact n (G.sym link))
  simp [xi,xj,ij] at b
lemma hole_nn (n : Nonneg A w) (x : V) : 0 ≤ holes G A w x :=
  sum_nonneg (n.mono (filter_subset ..))
lemma miss_pos (pw : Positive A w) (hj : j ∈ A) (n : ¬G.link i j) : 0 < holes G A w i :=
  sum_pos (pw.mono (filter_subset ..)) ⟨_,mem_filter.mpr ⟨hj,n⟩⟩
lemma load_nn (n : Nonneg A w) (i : V) : 0 ≤ load G A w i :=
  sum_nonneg fun j hj => mul_nonneg (n j hj) (G.nn _ _)
lemma hole_sum (h : Cap G X 2) (hi : i ∈ X) (hj : j ∈ X)
    (s : A ⊆ X) (n : ¬G.link i j) :
    Disjoint (missed G A i) (missed G A j) := by
  refine disjoint_left.mpr fun k hk h' => n ?_
  exact miss_full h (s (mem_filter.mp hk).1) Subset.rfl _ (mem_filter.mpr
    ⟨hi,fun e => (mem_filter.mp hk).2 (G.sym e)⟩) _ (mem_filter.mpr
      ⟨hj,fun e => (mem_filter.mp h').2 (G.sym e)⟩)
lemma hole_joint (h : Cap G X 2) (hi : i ∈ X) (hj : j ∈ X)
    (s : A ⊆ X) (n : ¬G.link i j) {f : V → ℝ} (nf : Nonneg A f) :
    (∑ a ∈ missed G A i, f a) + (∑ a ∈ missed G A j, f a) ≤ ∑ a ∈ A,f a := by
  rw [← sum_union (hole_sum h hi hj s n)]
  exact sum_le_sum_of_subset_of_nonneg (union_subset (filter_subset ..) (filter_subset ..))
    fun _ h _ => nf _ h
structure Split (X A B : Finset V) : Prop where
  join : A ∪ B = X
  sep : Disjoint A B
namespace Split
variable (d : Split X A B)
include d
lemma flip : Split X B A := ⟨(union_comm ..).trans d.join,d.sep.symm⟩
lemma left : A ⊆ X := d.join ▸ subset_union_left
lemma right : B ⊆ X := d.flip.left
lemma sum (f : V → ℝ) : (∑ i ∈ A,f i)+(∑ i ∈ B,f i) = ∑ i ∈ X,f i := by
  rw [← sum_union d.sep,d.join]
lemma rest : B = X\A := by
  rw [← d.join]
  ext i
  have n : i ∈ A → i ∈ B → False := fun h g => disjoint_left.mp d.sep h g
  simp only [mem_sdiff,mem_union]
  tauto
lemma move (hi : i ∈ A) : Split X (A.erase i) (insert i B) := by
  constructor
  · rw [← d.join]
    ext j
    simp only [mem_union,mem_insert,mem_erase]
    by_cases e : j = i
    · simp [e,hi]
    simp [e]
  exact disjoint_left.mpr fun j hj hk => (mem_insert.mp hk).elim
    (mem_erase.mp hj).1 (disjoint_left.mp d.sep (mem_erase.mp hj).2)
lemma gap_sum (G : Web V) (w : V → ℝ) :
    gap G X X w = gap G A A w + gap G B B w + 2*gap G A B w := by
  have k : gap G X X w = gap G A X w + gap G B X w := (d.sum _).symm
  have m (S : Finset V) : gap G X S w = gap G A S w + gap G B S w := (d.sum _).symm
  rw [k,gap_sym G A X,gap_sym G B X,m,m,gap_sym G B A]
  ring
lemma sq (G : Web V) (w : V → ℝ) :
    Packet617.sq G X w = Packet617.sq G B w + 2*rect G A B w w + Packet617.sq G A w := by
  rw [d.rest]
  exact sq_split G d.left w
end Split
lemma division (h : A ⊆ X) : Split X A (X\A) := by
  refine ⟨?_,disjoint_sdiff_self_right⟩
  ext i
  have : i ∈ A → i ∈ X := @h i
  simp only [mem_union,mem_sdiff]
  tauto
structure Best (G : Web V) (X A B : Finset V) (w : V → ℝ) : Prop extends Split X A B where
  top : ∀ {S T : Finset V}, Split X S T → gap G S T w ≤ gap G A B w
  pw : Positive X w
  cap : Cap G X 2
lemma choose (p : Positive X w) (h : Cap G X 2) :
    ∃ A B, Best G X A B w := by
  obtain ⟨A,hA,hm⟩ := exists_max_image X.powerset (fun S => gap G S (X\S) w)
    ⟨∅,mem_powerset.mpr (empty_subset _)⟩
  refine ⟨_,_,division (mem_powerset.mp hA),?_,p,h⟩
  intro S T spl
  rw [spl.rest]
  exact hm S (mem_powerset.mpr spl.left)
namespace Best
variable (d : Best G X A B w)
include d
lemma flip : Best G X B A w := ⟨d.toSplit.flip,fun e => (d.top e).trans_eq (gap_sym ..),d.pw,d.cap⟩
lemma swap (hi : i ∈ A) : holes G A w i ≤ holes G B w i := by
  have n := disjoint_left.mp d.sep hi
  have t := d.top (d.move hi)
  have u : gap G (A.erase i) (insert i B) w = w i * holes G (A.erase i) w i +
      gap G (A.erase i) B w := by
    rw [gap_sym,gap_sym G (A.erase i) B,gap,sum_insert n]
    rfl
  have v : gap G A B w = w i * holes G B w i+gap G (A.erase i) B w :=
    (add_sum_erase _ _ hi).symm
  have m : missed G (A.erase i) i = missed G A i := by
    ext x
    simp only [missed,mem_filter,mem_erase]
    exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨fun e => h.2 (e ▸ G.diag _),h.1⟩,h.2⟩⟩
  rw [u,v,holes,m] at t
  exact le_of_mul_le_mul_left (le_of_add_le_add_right t) (d.pw i (d.left hi))
end Best
def pairSum (G : Web V) (A : Finset V) (w : V → ℝ) (F : V → V → ℝ) :=
  ∑ i ∈ A, ∑ j ∈ missed G A i, w i * w j * F i j
lemma swapSum (G : Web V) (A : Finset V) (w : V → ℝ) (F : V → V → ℝ) :
    pairSum G A w F = pairSum G A w (fun i j => F j i) := by
  simp only [pairSum,missed,sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
    rw [mul_comm (w j),show G.link j i ↔ G.link i j from ⟨G.sym,G.sym⟩]
lemma sumPair_left (G : Web V) (A : Finset V) (w f : V → ℝ) :
    pairSum G A w (fun i _ => f i) = ∑ i ∈ A,w i * (holes G A w i * f i) := by
  simp only [pairSum,holes,sum_mul,mul_sum,mul_assoc]
lemma pairSum_of_gap (G : Web V) (A : Finset V) (w u : V → ℝ) (p : ℝ) :
    pairSum G A w (fun i j => u i * u j+p) =
      gap G A A (fun i => w i * u i) + p * gap G A A w := by
  simp only [pairSum,gap,holes,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
lemma pair_bound (pw : Positive A w) {f : V → ℝ} {F : V → V → ℝ}
    (nf : Nonneg A f)
    (p : ∀ i ∈ A, ∀ j ∈ A, ¬G.link i j →
      2 * F i j ≤ f i / holes G A w i + f j / holes G A w j) :
    pairSum G A w F ≤ ∑ i ∈ A,w i*f i := by
  let z := fun i => f i / holes G A w i
  have h : 2*pairSum G A w F ≤ pairSum G A w (fun i _ => z i) + pairSum G A w (fun _ j => z j) := by
    simp only [pairSum,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
    obtain ⟨hj,n⟩ := mem_filter.mp hj
    unfold z
    linarith only [mul_le_mul_of_nonneg_left (p i hi j hj n) (mul_nonneg (pw.nn _ hi) (pw.nn _ hj))]
  rw [swapSum G A w (fun _ j => z j),sumPair_left] at h
  have t : (∑ i ∈ A,w i*(holes G A w i*z i)) ≤ ∑ i ∈ A,w i*f i := by
    apply sum_le_sum
    intro i hi
    refine mul_le_mul_of_nonneg_left ?_ (pw.nn _ hi)
    unfold z
    by_cases e : holes G A w i = 0
    · simpa only [e,zero_mul] using nf i hi
    exact (mul_div_cancel₀ _ e).le
  linarith only [h,t]
namespace Best
variable (d : Best G X A B w)
include d
lemma simple (hi : i ∈ X) :
    (∑ j ∈ missed G X i,w j * holes G X w j) ≤ gap G A B w := by
  have h : missed G X i ⊆ X := filter_subset ..
  have a := d.top (division h)
  have id : gap G (missed G X i) X w = gap G (missed G X i) (missed G X i) w +
      gap G (missed G X i) (X\missed G X i) w := by
    rw [gap_sym G _ X,gap_sym G _ (X\_)]
    exact ((division h).sum _).symm
  rw [gap_full (miss_full d.cap hi Subset.rfl) Subset.rfl Subset.rfl,zero_add] at id
  exact id.le.trans a
lemma average : gap G X X w ^ 2 ≤ gap G A B w * (∑ i ∈ X,w i)^2 := by
  let m := ∑ i ∈ X,w i
  let h := holes G X w
  have u : (∑ i ∈ X,w i * (h i*h i)) ≤ gap G A B w * m := by
    rw [← sumPair_left,swapSum]
    unfold m
    rw [mul_comm,sum_mul]
    apply sum_le_sum
    intro i hi
    simp only [mul_assoc,← mul_sum]
    exact mul_le_mul_of_nonneg_left (d.simple hi) (d.pw.nn _ hi)
  rcases X.eq_empty_or_nonempty with e|ne
  · simp [e,gap]
  have p := sum_pos d.pw ne
  have v := (div_le_iff₀ p).mp (sq_sum_div_le_sum_sq_div X (fun i => w i*h i) d.pw)
  have k : (∑ i ∈ X,(w i*h i)^2/w i) = ∑ i ∈ X,w i * (h i*h i) := by
    exact sum_congr rfl fun i hi => by have := d.pw i hi; field_simp
  rw [k] at v
  exact v.trans ((mul_le_mul_of_nonneg_right u p.le).trans_eq (by unfold m;ring))
end Best
namespace Best
variable (d : Best G X A B w)
include d
lemma joint (hi : i ∈ A) (hj : j ∈ A) (n : ¬G.link i j) :
    (∑ k ∈ B, w k) ≤ load G B w i + load G B w j := by
  have u : holes G B w i + holes G B w j ≤ ∑ k ∈ B,w k :=
    hole_joint d.cap (d.left hi) (d.left hj) d.right n (d.pw.nn.mono d.right)
  linarith only [holes_add G B w i, holes_add G B w j,u]
lemma block (hi : i ∈ A) {k : V} (hk : k ∈ missed G A i) :
    holes G B w i ≤ load G B w k := by
  linarith only [d.joint hi (mem_filter.mp hk).1 (mem_filter.mp hk).2,holes_add G B w i]
lemma block_sum (hi : i ∈ A) (p : ℝ) :
    holes G A w i * (holes G B w i-p) ≤
      ∑ k ∈ missed G A i, w k * (load G B w k-p) := by
  rw [holes,sum_mul]
  exact sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (sub_le_sub (d.block hi hk) (le_refl p))
    (d.pw.nn _ (d.left (mem_filter.mp hk).1))
lemma nn (i : V) : 0 ≤ load G B w i := load_nn (d.pw.nn.mono d.right) i
lemma size (hi : i ∈ A) :
    (holes G A w i)^2 ≤ rect G A B w w := by
  have h := d.block_sum hi 0
  simp only [sub_zero] at h
  rw [rect_load]
  exact (show (holes G A w i)^2 ≤ holes G A w i*holes G B w i by
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left (d.swap hi) (hole_nn (d.pw.nn.mono d.left) _)).trans
      (h.trans (sum_le_sum_of_subset_of_nonneg (filter_subset ..)
        fun k hk _ => mul_nonneg (d.pw.nn _ (d.left hk)) (d.nn k)))
lemma deduct (hi : i ∈ A) (hj : j ∈ A) (n : ¬G.link i j)
    (price : ∀ k ∈ A, p ≤ load G B w k) :
    holes G A w i * holes G B w i + holes G A w j * holes G B w j +
      ((∑ k ∈ A,w k)-holes G A w i-holes G A w j)*p ≤ rect G A B w w := by
  have u := hole_joint d.cap (d.left hi) (d.left hj) d.left n
    (f:=fun k => w k*(load G B w k-p))
    (fun k hk => mul_nonneg (d.pw.nn _ (d.left hk)) (sub_nonneg.mpr (price k hk)))
  have v := (add_le_add (d.block_sum hi p) (d.block_sum hj p)).trans u
  simp only [mul_sub,sum_sub_distrib,← sum_mul] at v
  rw [rect_load]
  linarith only [v]
lemma crude (hi : i ∈ A) (hj : j ∈ A) (n : ¬G.link i j) :
    holes G A w i * holes G B w i + holes G A w j * holes G B w j ≤ rect G A B w w := by
  simpa using d.deduct hi hj n (p:=0) fun k _ => d.nn k
end Best
lemma pair_one (G : Web V) (A : Finset V) (w : V → ℝ) :
    pairSum G A w (fun _ _ => 1) = gap G A A w := by
  simp only [pairSum,gap,holes,mul_sum,mul_one]
def Local (G : Web V) (A B : Finset V) (w : V → ℝ) (p : ℝ) :=
  ∀ i ∈ A, ∀ j ∈ A, ¬G.link i j →
    holes G A w i*holes G B w i + holes G A w j*holes G B w j ≤ p
namespace Best
variable (d : Best G X A B w)
include d
lemma cover (hi : i ∈ A) (nu : 0 ≤ u) (lim : ∀ j ∈ B, holes G B w j ≤ u) :
    gap G B B w ≤ 2*u*load G B w i := by
  have s : 2*u*load G B w i = ∑ j ∈ B,w j*(2*u*G.hit i j) := by
    rw [load,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [← pair_one,s]
  have b (j : V) (hj : j ∈ B) (h : 0 < holes G B w j) : 2*G.hit i j ≤ 2*u*G.hit i j/holes G B w j :=
    (le_div_iff₀ h).mpr (by linarith only [mul_le_mul_of_nonneg_right (lim j hj) (G.nn i j)])
  apply pair_bound (d.pw.mono d.right) (fun j _ => mul_nonneg (mul_nonneg (by norm_num) nu) (G.nn i j))
  intro j hj k hk n
  have l : 1 ≤ G.hit i j+G.hit i k := by
    by_cases a : G.link i j
    · rw [G.on a]
      exact le_add_of_nonneg_right (G.nn _ _)
    have m : G.link i k := by
      by_contra v
      exact n (miss_full d.cap (d.left hi) d.right j (mem_filter.mpr ⟨hj,a⟩) k (mem_filter.mpr ⟨hk,v⟩))
    rw [G.on m]
    exact le_add_of_nonneg_left (G.nn _ _)
  have h := d.pw.mono d.right
  linarith only [l,b j hj (miss_pos h hk n),b k hk (miss_pos h hj (fun e => n (G.sym e)))]
lemma local_cut (pa : 0 < a) (wt : ∑ k ∈ A,w k = a)
    (lo : rect G A B w w ≤ 0.168*a^2) :
    Local G A B w (rect G A B w w - gap G B B w/2) := by
  have lim (j : V) (hj : j ∈ B) : holes G B w j ≤ 0.41*a := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [rect_sym] at lo
    linarith only [d.flip.size hj,lo,sq_nonneg a]
  let p := gap G B B w / (2*(0.41*a))
  have price (k : V) (hk : k ∈ A) : p ≤ load G B w k :=
    (div_le_iff₀' (by positivity : 0 < 2*(0.41*a))).mpr (d.cover hk (by positivity) lim)
  have np : 0 ≤ p := div_nonneg
    (sum_nonneg fun k hk => mul_nonneg (d.pw.nn _ (d.right hk))
      (hole_nn (d.pw.nn.mono d.right) k)) (by positivity)
  have eq : 2*(0.41*a)*p = gap G B B w := mul_div_cancel₀ _ (by positivity)
  intro i hi j hj n
  have r (i : V) (hi : i ∈ A) := mul_le_mul_of_nonneg_left (d.swap hi)
    (hole_nn (G:=G) (d.pw.nn.mono d.left) i)
  have q : holes G A w i + holes G A w j ≤ 0.59*a := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [d.crude hi hj n,lo,r i hi,r j hj,sq_nonneg (holes G A w i-holes G A w j),sq_nonneg a]
  have h := d.deduct hi hj n price
  rw [wt] at h
  linarith only [h,eq,mul_le_mul_of_nonneg_right q np]
lemma upper (g : Gauge r p) (pb : 0 < b) (wB : (∑ k ∈ B,w k)=b)
    (h : Local G A B w (r*b^2)) :
    gap G A A w ≤ 2*p*rect G A B w w := by
  rw [← pair_one,rect_load,mul_sum]
  simp_rw [mul_left_comm (2*p)]
  apply pair_bound (d.pw.mono d.left) (f:=fun i => 2*p*load G B w i) (fun i _ => mul_nonneg (mul_nonneg (by norm_num) g.np) (d.nn i))
  intro i hi j hj n
  have pi := miss_pos (d.pw.mono d.left) hj n
  have pj := miss_pos (d.pw.mono d.left) hi (fun e => n (G.sym e))
  have ei := holes_add G B w i
  have ej := holes_add G B w j
  rw [wB] at ei ej
  have joint := d.joint hi hj n
  rw [wB] at joint
  have l := g.pair pb pi pj (s:=load G B w i) (t:=load G B w j)
    (by linarith only [ei,d.swap hi]) (by linarith only [ej,d.swap hj]) joint
    (by rw [← eq_sub_of_add_eq ei,← eq_sub_of_add_eq ej]; exact h _ hi _ hj n)
  field_simp
  linarith only [l]
end Best
end Cutset
end
end Packet617
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Cutset
open Sharp (Gap)
variable {T U Q M E b a m j n K τ : ℝ}
def psi (δ T : ℝ) := (2+1.04*δ+T)*T
def rate (δ : ℝ) := δ/(1-δ)
def cut (E : ℝ) := min E 12
def part (δ E : ℝ) := 1-rate δ*cut E
def rebate (δ E : ℝ) := (1-δ)*(rate δ)^2*(2*cut E*E-(cut E)^2-E)
def down (w l : V → ℝ) (δ : ℝ) (i : V) := w i * part δ (l i-1)
structure Span (δ : ℝ) : Prop where
  ld : 0.04347 ≤ δ
  ud : δ ≤ 0.05883
namespace Span
variable (s : Span δ)
include s
lemma pd : 0 < δ := by linarith only [s.ld]
lemma md : 0 < 1-δ := by linarith only [s.ud]
lemma ps : 0 < 1-2*δ := by linarith only [s.ud]
lemma pn : 0 < rate δ := div_pos s.pd s.md
lemma rs : rate δ * (1-δ) = δ := div_mul_cancel₀ _ s.md.ne'
lemma ur : rate δ ≤ 0.06251 := (div_le_iff₀ s.md).mpr (by linarith only [s.ud])
lemma low (E : ℝ) : 0 ≤ part δ E := by
  unfold part cut
  linarith only [s.ur,mul_le_mul_of_nonneg_left (min_le_right E 12) s.pn.le]
lemma rich (g : E = 0 ∨ 1 ≤ E) : 0 ≤ rebate δ E := by
  apply mul_nonneg (mul_nonneg s.md.le (sq_nonneg _))
  unfold cut
  rcases g with rfl|g
  · norm_num
  rcases le_total E 12 with e|e
  · rw [min_eq_left e]
    nlinarith only [g]
  rw [min_eq_right e]
  linarith only [e]
lemma coefficient : 2*rate δ-rate δ^2 ≤ δ*(2+1.04*δ) := by
  unfold rate
  have := s.md
  field_simp
  linarith only [sq_nonneg δ,sq_nonneg (δ^2),sq_nonneg (δ*(1-δ))]
lemma cap (nj : 0 ≤ j) (uj : j ≤ (1-rate δ)*T) :
    (rate δ+(rate δ)^2)*j^2 ≤ δ*T^2 := by
  have nt : 0 ≤ T := nonneg_of_mul_nonneg_right (nj.trans uj) (by linarith only [s.ur])
  have e : δ ≤ rate δ := by linarith only [s.rs,mul_pos s.pn s.pd]
  have h : j ≤ (1-δ)*T := by linarith only [uj,mul_le_mul_of_nonneg_right e nt]
  have hh := pow_le_pow_left₀ nj h 2
  unfold rate
  have := s.md
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hh s.pd.le,hh]
end Span
def excess (G : Web V) (A : Finset V) (w l v : V → ℝ) (δ : ℝ) :=
  sq G A v - (1-δ)*normCost A w v - δ*(∑ i ∈ A,l i*v i)^2
def discount (A : Finset V) (w l : V → ℝ) (δ : ℝ) :=
  ∑ i ∈ A, w i * rebate δ (l i-1)
lemma length_eq (A : Finset V) (w l : V → ℝ) :
    (∑ i ∈ A,l i*w i) = (∑ i ∈ A,w i)+lengthCost A w l := by
  rw [lengthCost,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring
structure Side (A : Finset V) (w l : V → ℝ) (δ a T : ℝ) : Prop where
  span : Span δ
  pw : Positive A w
  space : Gap A l
  mass : (∑ i ∈ A,w i) = a
  len : lengthCost A w l = T
namespace Side
variable (s : Side A w l δ a T)
include s
lemma nt : 0 ≤ T := s.len ▸ len_nonneg s.pw.nn s.space.lower
lemma na : 0 ≤ a := s.mass ▸ sum_nonneg s.pw.nn
lemma ne {i : V} (hi : i ∈ A) : 0 ≤ l i-1 := sub_nonneg.mpr (s.space.lower _ hi)
lemma height {i : V} (hi : i ∈ A) : l i-1 = 0 ∨ 1 ≤ l i-1 := by
  rcases s.space i hi with h|h <;> [left;right] <;> linarith only [h]
lemma dn : Nonneg A (down w l δ) := fun i hi => mul_nonneg (s.pw.nn _ hi) (s.span.low _)
lemma du {i : V} (hi : i ∈ A) : down w l δ i ≤ w i := by
  exact mul_le_of_le_one_right (s.pw.nn i hi)
    (sub_le_self _ (mul_nonneg s.span.pn.le (le_min (s.ne hi) (by norm_num))))
lemma un : 0 ≤ discount A w l δ := sum_nonneg fun _ hi =>
  mul_nonneg (s.pw.nn _ hi) (s.span.rich (s.height hi))
lemma cheap : lengthCost A (down w l δ) l ≤ (1-rate δ)*T := by
  rw [← s.len,lengthCost,lengthCost,mul_sum]
  refine sum_le_sum fun i hi => ?_
  rcases s.height hi with e|e
  · rw [e,mul_zero,mul_zero,mul_zero]
  have c : 1 ≤ cut (l i-1) := le_min e (by norm_num)
  unfold down part
  linarith only [mul_le_mul_of_nonneg_right c
    (mul_nonneg (mul_nonneg (s.pw.nn _ hi) s.span.pn.le) (s.ne hi))]
lemma length :
    (∑ i ∈ A,l i*down w l δ i) ≤ a+(1-rate δ)*T := by
  rw [length_eq,← s.mass]
  exact add_le_add (sum_le_sum fun _ hi => s.du hi) s.cheap
lemma correction :
    (1-δ)*(2*(∑ i ∈ A,down w l δ i)-normCost A w (down w l δ)-
      2*rate δ*lengthCost A (down w l δ) l) =
      (1-δ)*(a-(2*rate δ-rate δ^2)*T) + discount A w l δ := by
  rw [← s.mass,← s.len]
  simp only [normCost,lengthCost,discount,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  have wi := s.pw i hi
  unfold down part rebate
  field_simp
  ring
lemma own (G : Web V) :
    (1-δ)*(a-1-δ*psi δ T)+discount A w l δ ≤
      excess G A w l (down w l δ) δ + gap G A A (down w l δ) := by
  let v := down w l δ
  let j := lengthCost A v l
  let m := ∑ i ∈ A,v i
  have h : gap G A A v + sq G A v = m*m := gap_id G A A v
  have k := s.span.cap (len_nonneg s.dn s.space.lower) s.cheap
  have p := mul_le_mul_of_nonneg_right s.span.coefficient s.nt
  have md := s.span.md.le
  unfold excess psi
  rw [length_eq]
  dsimp only [m,v] at h
  linarith only [s.correction,h,
    mul_le_mul_of_nonneg_left k md,mul_le_mul_of_nonneg_left p md,
    mul_nonneg md (sq_nonneg (m-1-rate δ*j)),
    congrArg (fun k => k*(2*m*j+j^2)) s.span.rs]
end Side
lemma Split.pay {u : V → ℝ} (d : Split X A B) (pal : Pal G X w l δ)
    (nv : Nonneg A v) (nu : Nonneg B u) :
    excess G A w l v δ + excess G B w l u δ +
      2*(rect G A B v u-δ*(∑ i ∈ A,l i*v i)*(∑ i ∈ B,l i*u i)) ≤ 0 := by
  let f := fun i => if i ∈ A then v i else u i
  have a : ∀ i ∈ A,f i = v i := fun _ hi => if_pos hi
  have b : ∀ i ∈ B,f i = u i := fun _ hi => if_neg (disjoint_left.mp d.sep.symm hi)
  have h := pal f (by
    intro i hi
    rw [← d.join] at hi
    rcases mem_union.mp hi with e|e
    · rw [a _ e];exact nv _ e
    rw [b _ e];exact nu _ e)
  have n : normCost X w f = normCost A w v+normCost B w u := by
    rw [normCost,← d.sum]
    exact congrArg₂ (·+·) (sum_congr rfl fun i hi => by rw [a _ hi])
      (sum_congr rfl fun i hi => by rw [b _ hi])
  have e : (∑ i ∈ X,l i*f i) = (∑ i ∈ A,l i*v i)+(∑ i ∈ B,l i*u i) := by
    rw [← d.sum]
    exact congrArg₂ (·+·) (sum_congr rfl fun i hi => by rw [a _ hi])
      (sum_congr rfl fun i hi => by rw [b _ hi])
  rw [d.sq,Packet617.sq,Packet617.sq,Arcs.rect_eq_of_agree G b b,
    Arcs.rect_eq_of_agree G a b,Arcs.rect_eq_of_agree G a a,n,e] at h
  unfold excess Packet617.sq
  linarith only [h]
lemma average_sq (n : Nonneg A v) (f : V → ℝ) :
    (∑ i ∈ A,v i*f i)^2 ≤ (∑ i ∈ A,v i)*(∑ i ∈ A,v i*(f i)^2) := by
  have h : 2*(∑ i ∈ A,v i*f i)*(∑ j ∈ A,v j*f j) ≤
      (∑ i ∈ A,v i*(f i)^2)*(∑ j ∈ A,v j) + (∑ i ∈ A,v i)*(∑ j ∈ A,v j*(f j)^2) := by
    rw [mul_sum _ _ (2:ℝ),sum_mul,sum_mul,sum_mul,← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib]
    exact sum_le_sum fun j hj => by
      linarith only [mul_nonneg (mul_nonneg (n _ hi) (n _ hj)) (sq_nonneg (f i-f j))]
  linarith only [h]
def loadFee (δ T E : ℝ) := 1-δ+δ/(1-2*δ)*T*E
def byRate (w f : V → ℝ) (i : V) := w i * f i
lemma Side.cauchy (s : Side A w l δ a T) (f : V → ℝ) :
    lengthCost A (byRate w f) l ^ 2 ≤ T*(∑ i ∈ A,w i*(l i-1)*(f i)^2) := by
  have g := average_sq (v:=fun i => w i*(l i-1)) (A:=A)
    (fun _ hi => mul_nonneg (s.pw.nn _ hi) (s.ne hi)) f
  rw [← s.len]
  refine le_trans (le_of_eq ?_) g
  congr 1
  exact sum_congr rfl fun i _ => by unfold byRate;ring
lemma Side.outside (s : Side A w l δ a T) (cp : Cap G A 2) (nf : Nonneg A f) :
    -(∑ i ∈ A,w i*(loadFee δ T (l i-1)*(f i)^2)) ≤ excess G A w l (byRate w f) δ := by
  let v := byRate w f
  let m := ∑ i ∈ A,v i
  let u := lengthCost A v l
  have hv : Nonneg A v := fun _ hi => mul_nonneg (s.pw.nn _ hi) (nf _ hi)
  have c := cp.lower hv
  norm_num at c
  have r : normCost A w v = ∑ i ∈ A,w i*(f i)^2 := by
    refine sum_congr rfl fun i hi => ?_
    have := s.pw i hi
    unfold v byRate
    field_simp
  have x : δ*(m+u)^2 ≤ m^2/2+δ/(1-2*δ)*u^2 := by
    have p := s.span.ps
    apply le_of_mul_le_mul_left _ p
    rw [mul_add (1-2*δ),← mul_assoc (1-2*δ) (δ/(1-2*δ)),mul_div_cancel₀ _ p.ne']
    linarith only [sq_nonneg ((1-2*δ)*m-2*δ*u)]
  have y : (∑ i ∈ A,w i*(loadFee δ T (l i-1)*(f i)^2)) =
      (1-δ)*(∑ i ∈ A,w i*(f i)^2)+δ/(1-2*δ)*(T*∑ i ∈ A,w i*(l i-1)*(f i)^2) := by
    rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by unfold loadFee;ring
  unfold excess
  rw [length_eq A _ l]
  linarith only [c,x,r,y,mul_le_mul_of_nonneg_left (s.cauchy f) (div_nonneg s.span.pd.le s.span.ps.le),
    congrArg (fun x => (1-δ)*x) r]
def offer (δ b U E y : ℝ) :=
  y - rate δ * U - δ*(b+(1-rate δ)*U)*(1+E)
def price (δ b T U E y : ℝ) := max 0 (offer δ b U E y) / loadFee δ T E
def gain (δ b T U E y : ℝ) := (max 0 (offer δ b U E y))^2 / loadFee δ T E
lemma Span.pos (s : Span δ) (n : 0 ≤ T) (p : 0 ≤ E) : 0 < loadFee δ T E :=
  add_pos_of_pos_of_nonneg s.md (mul_nonneg
    (mul_nonneg (div_nonneg s.pd.le s.ps.le) n) p)
lemma gain_id (s : Span δ) (n : 0 ≤ T) (p : 0 ≤ E) (y : ℝ) :
    let z := price δ b T U E y
    gain δ b T U E y = 2*z*offer δ b U E y-loadFee δ T E*z^2 := by
  dsimp only [price,gain]
  rcases le_total 0 (offer δ b U E y) with l|l
  · rw [max_eq_right l]
    have h := s.pos n p
    field_simp
    ring
  rw [max_eq_left l]
  simp
lemma Side.drop (s : Side B w l δ b U) (G : Web V) (i : V) :
    load G B w i - rate δ*U ≤ load G B (down w l δ) i := by
  rw [← s.len,lengthCost,load,load,mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun j hj => ?_
  have k : 0 ≤ cut (l j-1) := le_min (s.ne hj) (by norm_num)
  have t : cut (l j-1)*G.hit i j ≤ l j-1 :=
    (mul_le_of_le_one_right k (G.ub i j)).trans (min_le_left ..)
  unfold down part
  linarith only [mul_le_mul_of_nonneg_left t (mul_nonneg (s.pw.nn _ hj) s.span.pn.le)]
def reward (G : Web V) (A B : Finset V) (w l : V → ℝ) (δ b T U : ℝ) :=
  ∑ i ∈ A, w i*gain δ b T U (l i-1) (load G B w i)
lemma Side.award (d : Split X A B) (s : Side A w l δ a T) (t : Side B w l δ b U)
    (cp : Cap G A 2) (pal : Pal G X w l δ) :
    (1-δ)*(b-1-δ*psi δ U)+discount B w l δ+reward G A B w l δ b T U ≤
      gap G B B (down w l δ) := by
  let f := fun i => price δ b T U (l i-1) (load G B w i)
  let h := down w l δ
  have n : Nonneg A f := fun i hi => div_nonneg (le_max_left ..)
    (s.span.pos s.nt (s.ne hi)).le
  have u : reward G A B w l δ b T U =
      2*(∑ i ∈ A,byRate w f i * offer δ b U (l i-1) (load G B w i)) -
        ∑ i ∈ A,w i*(loadFee δ T (l i-1)*(f i)^2) := by
    rw [reward,mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [gain_id s.span s.nt (s.ne hi)]
    dsimp only [byRate,f]
    ring
  have y : (∑ i ∈ A,byRate w f i * offer δ b U (l i-1) (load G B w i)) ≤
      rect G A B (byRate w f) h-δ*(∑ i ∈ A,l i*byRate w f i)*(∑ i ∈ B,l i*h i) := by
    rw [rect_load,mul_sum _ _ δ,sum_mul,← sum_sub_distrib]
    refine sum_le_sum fun i hi => ?_
    rw [show δ*(l i*byRate w f i)*(∑ j ∈ B,l j*h j) =
        byRate w f i*(δ*(∑ j ∈ B,l j*h j)*l i) by ring,← mul_sub]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (s.pw.nn _ hi) (n _ hi))
    unfold offer h
    linarith only [t.drop G i,mul_le_mul_of_nonneg_right t.length
      (mul_nonneg s.span.pd.le (zero_le_one.trans (s.space.lower i hi)))]
  have z := d.pay pal (v:=byRate w f) (fun i hi => mul_nonneg (s.pw.nn _ hi) (n _ hi)) t.dn
  linarith only [s.outside cp n,z,u,y,t.own G]
lemma reward_nn (s : Side A w l δ a T) (G : Web V) (B : Finset V) (b U : ℝ) :
    0 ≤ reward G A B w l δ b T U :=
  sum_nonneg fun _ hi => mul_nonneg (s.pw.nn _ hi)
    (div_nonneg (sq_nonneg _) (s.span.pos s.nt (s.ne hi)).le)
lemma Side.downGap (s : Side A w l δ a T) (G : Web V) :
    gap G A A (down w l δ) ≤ gap G A A w := by
  refine sum_le_sum fun i hi => mul_le_mul (s.du hi) ?_ (hole_nn s.dn i) (s.pw.nn _ hi)
  exact sum_le_sum fun j hj => s.du (mem_filter.mp hj).1
end Cutset
end
end Packet617
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Cutset
variable {u v z p q r a b c : ℝ}
namespace Best
variable (d : Best G X A B w)
include d
lemma firm_cut (pa : 0 < a) (wt : ∑ k ∈ A,w k = a)
    (lo : rect G A B w w ≤ 0.136*a^2) :
    Local G A B w (rect G A B w w - 0.64*gap G B B w) := by
  have lim (j : V) (hj : j ∈ B) : holes G B w j ≤ 0.37*a := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [rect_sym] at lo
    linarith only [d.flip.size hj,lo,sq_nonneg a]
  let p := gap G B B w / (2*(0.37*a))
  have price (k : V) (hk : k ∈ A) : p ≤ load G B w k :=
    (div_le_iff₀' (by positivity : 0 < 2*(0.37*a))).mpr (d.cover hk (by positivity) lim)
  have np : 0 ≤ p := div_nonneg
    (sum_nonneg fun k hk => mul_nonneg (d.pw.nn _ (d.right hk))
      (hole_nn (d.pw.nn.mono d.right) k)) (by positivity)
  have eq : 2*(0.37*a)*p = gap G B B w := mul_div_cancel₀ _ (by positivity)
  intro i hi j hj n
  have r (i : V) (hi : i ∈ A) := mul_le_mul_of_nonneg_left (d.swap hi)
    (hole_nn (G:=G) (d.pw.nn.mono d.left) i)
  have q : holes G A w i + holes G A w j ≤ 0.522*a := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [d.crude hi hj n,lo,r i hi,r j hj,sq_nonneg (holes G A w i-holes G A w j),sq_nonneg a]
  have h := d.deduct hi hj n price
  rw [wt] at h
  linarith only [h,eq,mul_nonneg pa.le np,mul_le_mul_of_nonneg_right q np]
end Best
namespace Sage
variable {M T Q m : ℝ}
def phi (δ T Q : ℝ) := (2+1.04*δ+T)*T + 0.8*Q
structure Envelope (δ M T Q : ℝ) : Prop where
  ld : 0.04347 ≤ δ
  ud : δ ≤ 0.05883
  nm : 0 ≤ M
  nt : 0 ≤ T
  ut : T ≤ 0.67
  top : Q+1.53*T ≤ 1.026
  pal : Q ≤ δ*((2+M+T)^2-(2+M))
  bad : δ*phi δ T Q ≤ M
def wall (M : ℝ) := 0.164+1.164*M+0.541*M^2
def lbs (δ M T : ℝ) := wall M - δ*((2+M+T)^2-(2+M)) +
  0.062*(wall M-1.026+1.53*T)+1.161*(δ*phi δ T (wall M)-M)
lemma lbs_pos (M T : ℝ) : 0 < lbs 0.05883 M T := by
  unfold lbs wall phi
  linarith only [
    sq_nonneg (2*0.545272945464*M-2*0.05883*T-0.037719522144),
    sq_nonneg (2*(0.545272945464*0.00947163-0.05883^2)*T-
      (0.05883*0.037719522144-0.545272945464*0.000322172288616))]
def wall2 (M : ℝ) := 0.1532+1.1532*M+0.5383*M^2
def lbs2 (δ M T : ℝ) := wall2 M - δ*((2+M+T)^2-(2+M)) +
  0.058*(wall2 M-1.026+1.53*T)+1.149*(δ*phi δ T (wall2 M)-M)
lemma lbs2_pos (M T : ℝ) : 0 < lbs2 0.054 M T := by
  unfold lbs2 wall2 phi
  linarith only [
    sq_nonneg (2*0.54224088944*M-2*0.054*T-0.03367324224),
    sq_nonneg (2*(0.54224088944*0.008046-0.054^2)*T-
      (0.054*0.03367324224-0.54224088944*0.00031650336))]
namespace Envelope
variable (s : Envelope δ M T Q)
include s
lemma pd : 0 < δ := by linarith only [s.ld]
lemma bound : Q ≤ wall M := by
  have h : 0 ≤ (2+M+T)^2-(2+M) -
      1.161*((2+1.04*(0.05883+δ)+T)*T+0.8*wall M) := by
    unfold wall
    linarith only [s.nm,s.nt,sq_nonneg M,mul_nonneg s.nm s.nt,mul_le_mul_of_nonneg_right s.ud s.nt,
      mul_le_mul_of_nonneg_right s.ut s.nt]
  have w : 0 < lbs δ M T := by
    apply (lbs_pos M T).trans_le
    unfold lbs phi
    linarith only [mul_nonneg (sub_nonneg.mpr s.ud) h]
  by_contra! g
  have t := mul_le_mul_of_nonneg_left g.le s.pd.le
  have u := s.bad
  unfold lbs phi at w
  unfold phi at u
  linarith only [s.top,s.pal,u,t,g,w]
lemma lower : 0.459*(2+M)^2 ≤ (2+M)^2-(2+M)-Q := by
  have l := s.bound
  unfold wall at l
  linarith only [l]
lemma bound2 (d : δ ≤ 0.054) : Q ≤ wall2 M := by
  have h : 0 ≤ (2+M+T)^2-(2+M) -
      1.149*((2+1.04*(0.054+δ)+T)*T+0.8*wall2 M) := by
    unfold wall2
    linarith only [s.nm,s.nt,sq_nonneg M,mul_nonneg s.nm s.nt,mul_le_mul_of_nonneg_right d s.nt,
      mul_le_mul_of_nonneg_right s.ut s.nt]
  have w : 0 < lbs2 δ M T := by
    apply (lbs2_pos M T).trans_le
    unfold lbs2 phi
    linarith only [mul_nonneg (sub_nonneg.mpr d) h]
  by_contra! g
  have t := mul_le_mul_of_nonneg_left g.le s.pd.le
  have u := s.bad
  unfold lbs2 phi at w
  unfold phi at u
  linarith only [s.top,s.pal,u,t,g,w]
lemma low (d : δ ≤ 0.054) : 0.4617*(2+M)^2 ≤ (2+M)^2-(2+M)-Q := by
  have l := s.bound2 d
  unfold wall2 at l
  linarith only [l]
lemma high (h : 0.536 ≤ T) : 0.468*(2+M)^2 ≤ (2+M)^2-(2+M)-Q := by
  by_contra! g
  have u : 0 ≤ Q := by linarith only [g,s.nm,sq_nonneg M]
  have c := s.bad
  unfold phi at c
  linarith only [c,g,s.nm,sq_nonneg (M-0.067),s.top,h,mul_le_mul_of_nonneg_right s.ld u,
    mul_le_mul_of_nonneg_right s.ld s.nt, mul_le_mul_of_nonneg_right s.ld (sq_nonneg T),
    mul_le_mul_of_nonneg_right (show 0.04347^2 ≤ δ^2 by nlinarith only [s.ld]) s.nt,
    mul_le_mul_of_nonneg_right h s.nt]
lemma mid (d : 0.054 ≤ δ) (h : 0.51 ≤ T) : 0.4627*(2+M)^2 ≤ (2+M)^2-(2+M)-Q := by
  by_contra! g
  have u : 0 ≤ Q := by linarith only [g,s.nm,sq_nonneg M]
  have c := s.bad
  unfold phi at c
  linarith only [c,g,s.nm,sq_nonneg (M-0.081),s.top,h,mul_le_mul_of_nonneg_right d u,
    mul_le_mul_of_nonneg_right d s.nt, mul_le_mul_of_nonneg_right d (sq_nonneg T),
    mul_le_mul_of_nonneg_right (show 0.054^2 ≤ δ^2 by nlinarith only [d]) s.nt,
    mul_le_mul_of_nonneg_right h s.nt]
end Envelope
structure Frame (G : Web V) (X A B : Finset V) (w : V → ℝ) : Prop extends Best G X A B w where
  pm : 0 < ∑ i ∈ X,w i
  dense : 0.459*(∑ i ∈ X,w i)^2 ≤ gap G X X w
lemma top0 : Gauge 0.187 0.226 :=
  ⟨by norm_num,by norm_num,by norm_num,0.27645,by norm_num,by norm_num,by norm_num⟩
lemma top1 : Gauge 0.1631 0.206 :=
  ⟨by norm_num,by norm_num,by norm_num,0.25608,by norm_num,by norm_num,by norm_num⟩
lemma top2 : Gauge 0.121 0.17 :=
  ⟨by norm_num,by norm_num,by norm_num,0.2173,by norm_num,by norm_num,by norm_num⟩
lemma top3 : Gauge 0.1124 0.162 :=
  ⟨by norm_num,by norm_num,by norm_num,0.2087,by norm_num,by norm_num,by norm_num⟩
lemma top4 : Gauge 0.1067 0.157 :=
  ⟨by norm_num,by norm_num,by norm_num,0.20296,by norm_num,by norm_num,by norm_num⟩
namespace Frame
variable (d : Frame G X A B w)
include d
lemma flip : Frame G X B A w := ⟨d.toBest.flip,d.pm,d.dense⟩
lemma cut : 0.210681*(∑ i ∈ X,w i)^2 ≤ gap G A B w := by
  apply le_of_mul_le_mul_right _ (pow_pos d.pm 2)
  linarith only [d.average,pow_le_pow_left₀ (show 0 ≤ 0.459*(∑ i ∈ X,w i)^2 by positivity) d.dense 2]
lemma cross_nn : 0 ≤ rect G A B w w := rect_nn G (d.pw.nn.mono d.left) (d.pw.nn.mono d.right)
lemma pos : 0 < ∑ i ∈ B,w i := by
  have h : 0 < (∑ i ∈ A,w i)*(∑ i ∈ B,w i) := by
    rw [← gap_id G A B]
    exact add_pos_of_pos_of_nonneg (lt_of_lt_of_le (mul_pos (by norm_num) (pow_pos d.pm 2)) d.cut) d.cross_nn
  exact pos_of_mul_pos_right h (sum_nonneg (d.pw.nn.mono d.left))
lemma small : rect G A B w w ≤ 0.187*(∑ i ∈ B,w i)^2 := by
  have c := d.sum w
  have v := congrArg (fun k => k * (∑ i ∈ B,w i)) c
  linarith only [v,gap_id G A B w,d.cut,sq_nonneg
    (0.421362*(∑ i ∈ X,w i)-(∑ i ∈ B,w i)),sq_nonneg (∑ i ∈ B,w i)]
lemma budget : rect G A B w w - (gap G A A w+gap G B B w)/2 ≤
    0.08933*(∑ i ∈ B,w i)^2 := by
  have v := congrArg (fun k => k * (∑ i ∈ B,w i)) (d.sum w)
  linarith only [v,gap_id G A B w,d.gap_sum G w,d.dense,sq_nonneg
    (0.459*(∑ i ∈ X,w i)-(∑ i ∈ B,w i)),sq_nonneg (∑ i ∈ B,w i)]
lemma coarse (g : Gauge r p) (h : rect G A B w w ≤ r*(∑ i ∈ B,w i)^2) :
    gap G A A w ≤ 2*p*rect G A B w w :=
  d.upper g d.pos rfl fun _ hi _ hj n => (d.crude hi hj n).trans h
lemma first : gap G A A w ≤ 2*0.226*rect G A B w w := d.coarse top0 d.small
lemma narrow : rect G A B w w ≤ 0.1631*(∑ i ∈ B,w i)^2 := by
  have k := d.flip.first
  rw [rect_sym] at k
  linarith only [d.first,k,d.budget,sq_nonneg (∑ i ∈ B,w i)]
lemma refineCut : Local G A B w (rect G A B w w - gap G B B w/2) := by
  apply d.local_cut d.flip.pos rfl
  rw [rect_sym]
  linarith only [d.flip.narrow,sq_nonneg (∑ i ∈ A,w i)]
lemma better (g : Gauge r p) (h : rect G A B w w - gap G B B w/2 ≤ r*(∑ i ∈ B,w i)^2) :
    gap G A A w ≤ 2*p*rect G A B w w :=
  d.upper g d.pos rfl fun _ hi _ hj n => (d.refineCut _ hi _ hj n).trans h
lemma sec : gap G A A w ≤ 2*0.206*rect G A B w w := d.coarse top1 d.narrow
lemma third : gap G A A w ≤ 2*0.17*rect G A B w w := by
  have k := d.flip.sec
  rw [rect_sym] at k
  apply d.better top2
  linarith only [d.sec,k,d.budget,sq_nonneg (∑ i ∈ B,w i)]
lemma fourth : gap G A A w ≤ 2*0.162*rect G A B w w := by
  have k := d.flip.third
  rw [rect_sym] at k
  apply d.better top3
  linarith only [d.third,k,d.budget,sq_nonneg (∑ i ∈ B,w i)]
lemma strong : Local G A B w (rect G A B w w - 0.64*gap G B B w) := by
  apply d.firm_cut d.flip.pos rfl
  have k := d.fourth
  rw [rect_sym]
  rw [rect_sym] at k
  linarith only [d.flip.fourth,k,d.flip.budget,sq_nonneg (∑ i ∈ A,w i)]
lemma nnB : 0 ≤ gap G B B w :=
  sum_nonneg fun i hi => mul_nonneg (d.pw.nn _ (d.right hi)) (hole_nn (d.pw.nn.mono d.right) i)
lemma final : gap G A A w ≤ 2*0.157*rect G A B w w := by
  apply d.upper top4 d.pos rfl
  intro i hi j hj n
  linarith only [d.strong _ hi _ hj n,d.fourth,d.budget,d.nnB,sq_nonneg (∑ i ∈ B,w i)]
lemma internal : gap G A A w ≤ 0.041*(∑ i ∈ B,w i)^2 := by
  have k := d.flip.final
  rw [rect_sym] at k
  linarith only [d.final,k,d.budget,sq_nonneg (∑ i ∈ B,w i)]
lemma shield (i : V) (hi : i ∈ A) (j : V) (hj : j ∈ A) (n : ¬G.link i j) :
    0.843*(holes G A w i*holes G B w i + holes G A w j*holes G B w j) ≤
      (∑ i ∈ X,w i)*(∑ i ∈ B,w i) - (∑ i ∈ B,w i)^2 - gap G X X w/2 := by
  have v := congrArg (fun k => k * (∑ i ∈ B,w i)) (d.sum w)
  linarith only [v,gap_id G A B w,d.gap_sum G w,d.strong i hi j hj n,d.final,d.nnB]
lemma plain : Local G A B w (0.106*(∑ i ∈ B,w i)^2) := by
  intro i hi j hj n
  linarith only [d.strong _ hi _ hj n,d.final,d.budget,d.nnB,sq_nonneg (∑ i ∈ B,w i)]
lemma high (h : 0.468*(∑ i ∈ X,w i)^2 ≤ gap G X X w) :
    Local G A B w (0.082*(∑ i ∈ B,w i)^2) := by
  intro i hi j hj n
  linarith only [d.shield i hi j hj n,h,sq_nonneg
    (0.468*(∑ i ∈ X,w i)-(∑ i ∈ B,w i)),sq_nonneg (∑ i ∈ B,w i)]
lemma low (h : 0.4617*(∑ i ∈ X,w i)^2 ≤ gap G X X w) :
    Local G A B w (0.0986*(∑ i ∈ B,w i)^2) := by
  intro i hi j hj n
  linarith only [d.shield i hi j hj n,h,sq_nonneg
    (0.4617*(∑ i ∈ X,w i)-(∑ i ∈ B,w i)),sq_nonneg (∑ i ∈ B,w i)]
lemma mid (h : 0.4627*(∑ i ∈ X,w i)^2 ≤ gap G X X w) :
    Local G A B w (0.096*(∑ i ∈ B,w i)^2) := by
  intro i hi j hj n
  linarith only [d.shield i hi j hj n,h,sq_nonneg
    (0.4627*(∑ i ∈ X,w i)-(∑ i ∈ B,w i)),sq_nonneg (∑ i ∈ B,w i)]
lemma large (h : 1.01 ≤ ∑ i ∈ B,w i) (m : (∑ i ∈ X,w i) ≤ 2.117) :
    Local G A B w (0.1042*(∑ i ∈ B,w i)^2) := by
  have e : 0.0376*(∑ i ∈ B,w i) ≤ (∑ i ∈ B,w i)-0.459*(∑ i ∈ X,w i) := by
    linarith only [h,m]
  intro i hi j hj n
  linarith only [d.shield i hi j hj n,d.dense,pow_le_pow_left₀
    (mul_nonneg (by norm_num) d.pos.le) e 2,sq_nonneg (∑ i ∈ B,w i)]
lemma huge (h : 1.019 ≤ ∑ i ∈ B,w i) (m : (∑ i ∈ X,w i) ≤ 2.117) :
    Local G A B w (0.1033*(∑ i ∈ B,w i)^2) := by
  have e : 0.046*(∑ i ∈ B,w i) ≤ (∑ i ∈ B,w i)-0.459*(∑ i ∈ X,w i) := by
    linarith only [h,m]
  intro i hi j hj n
  linarith only [d.shield i hi j hj n,d.dense,pow_le_pow_left₀
    (mul_nonneg (by norm_num) d.pos.le) e 2,sq_nonneg (∑ i ∈ B,w i)]
end Frame
variable {U : ℝ}
lemma Frame.minimum (d : Frame G X A B w) (s : Side A w l δ a T) (t : Side B w l δ b U)
    (pal : Pal G X w l δ) (e : Envelope δ (a+b-2) (T+U) Q) (nq : 0 ≤ Q) :
    0.95+0.09*U ≤ b := by
  have o := t.award d.toSplit.flip s (d.cap.mono d.right) pal
  have j := d.internal
  rw [t.mass] at j
  have l := (o.trans (s.downGap G)).trans j
  have u : (1-δ)*(a-1-δ*psi δ T) ≤ 0.041*b^2 :=
    le_trans (le_add_of_nonneg_right s.un)
      ((le_add_of_nonneg_right (reward_nn t G A a T)).trans l)
  by_contra! no
  have ut : U ≤ 0.67 := by linarith only [s.nt,e.ut]
  have b0 : b ≤ 1.011 := by linarith only [ut,no]
  have bg : (1-δ)*0.046 ≤ (1-δ)*(a-1-δ*psi δ T) := by
    apply mul_le_mul_of_nonneg_left _ s.span.md.le
    have h := e.bad
    unfold phi at h
    unfold psi
    linarith only [no,h,mul_nonneg e.pd.le nq,mul_le_mul_of_nonneg_right e.ld t.nt,
      mul_nonneg e.pd.le (sq_nonneg U),mul_nonneg (sq_nonneg δ) t.nt,ut,
      mul_nonneg (mul_nonneg e.pd.le s.nt) t.nt]
  linarith only [bg,u,pow_le_pow_left₀ t.na b0 2,e.ud]
lemma Frame.grow (d : Frame G X A B w) (s : Side A w l δ a T) (t : Side B w l δ b U)
    (pal : Pal G X w l δ) (e : Envelope δ (a+b-2) (T+U) Q) (nq : 0 ≤ Q)
    (ld : 0.054 ≤ δ) :
    1+0.054*(2.045+U)*U ≤ b+0.0436*b^2 := by
  have o := t.award d.toSplit.flip s (d.cap.mono d.right) pal
  have j := d.internal
  rw [t.mass] at j
  have l := (o.trans (s.downGap G)).trans j
  have u : (1-δ)*(a-1-δ*psi δ T) ≤ 0.041*b^2 :=
    le_trans (le_add_of_nonneg_right s.un)
      ((le_add_of_nonneg_right (reward_nn t G A a T)).trans l)
  have k : a-1-δ*psi δ T ≤ 0.0436*b^2 := by
    apply le_of_mul_le_mul_left _ s.span.md
    linarith only [u,mul_le_mul_of_nonneg_right e.ud (sq_nonneg b),sq_nonneg b]
  have v := e.bad
  unfold phi at v
  unfold psi at k
  linarith only [k,v,mul_nonneg e.pd.le nq,mul_le_mul_of_nonneg_right ld t.nt,
    mul_le_mul_of_nonneg_right ld (sq_nonneg U),t.nt,
    mul_le_mul_of_nonneg_right (show 0.054^2 ≤ δ^2 by nlinarith only [ld]) t.nt,
    mul_nonneg (mul_nonneg e.pd.le s.nt) t.nt]
lemma floor1 (p : 0 < b) (k : 1+0.054*(2.045+U)*U ≤ b+0.0436*b^2)
    (u : 0.3 ≤ U/b) : 0.994 ≤ b := by
  by_contra! v
  have a := (le_div_iff₀ p).mp u
  linarith only [k,v,a,pow_le_pow_left₀ (mul_nonneg (by norm_num) p.le) a 2,
    pow_le_pow_left₀ p.le v.le 2]
lemma floor2 (p : 0 < b) (k : 1+0.054*(2.045+U)*U ≤ b+0.0436*b^2)
    (u : 0.41 ≤ U/b) : 1.01 ≤ b := by
  by_contra! v
  have a := (le_div_iff₀ p).mp u
  linarith only [k,v,a,pow_le_pow_left₀ (mul_nonneg (by norm_num) p.le) a 2,
    pow_le_pow_left₀ p.le v.le 2]
lemma floor3 (p : 0 < b) (k : 1+0.054*(2.045+U)*U ≤ b+0.0436*b^2)
    (u : 0.465 ≤ U/b) : 1.019 ≤ b := by
  by_contra! v
  have a := (le_div_iff₀ p).mp u
  linarith only [k,v,a,pow_le_pow_left₀ (mul_nonneg (by norm_num) p.le) a 2,
    pow_le_pow_left₀ p.le v.le 2]
end Sage
end Cutset
end
end Packet617
namespace Packet617
namespace Cutset.Sage
open Bits
open scoped Classical
noncomputable section
structure Setting where
  r : ℝ
  top : ℝ
  high : ℝ
  low : ℝ
  dmin : ℝ
  dmax : ℝ
  base : ℝ
  k : ℝ
  c : ℝ
  a : ℝ
  b : ℝ
def field0 : Setting := ⟨0.082,0.67,0.664,0,0.04347,0.05883,0.95,13,0.533,1.8,12.05⟩
def field1 : Setting := ⟨0.106,0.536,0.3,0,0.04347,0.05883,0.95,9,0.477,1.284,14.52⟩
def field2 : Setting := ⟨0.0986,0.536,0.537,0.3,0.04347,0.054,0.975,10.5,0.51765,1.451,15.26⟩
def field3 : Setting := ⟨0.096,0.536,0.537,0.3,0.054,0.05883,0.994,10.5,0.504,1.581,14.1⟩
def field4 : Setting := ⟨0.106,0.51,0.41,0.3,0.054,0.05883,0.994,9.5,0.5035,1.362,15.67⟩
def field5 : Setting := ⟨0.1042,0.51,0.465,0.41,0.054,0.05883,1.01,9.5,0.49495,1.452,15.17⟩
def field6 : Setting := ⟨0.1033,0.51,0.501,0.465,0.054,0.05883,1.019,9.5,0.490675,1.516,14.76⟩
namespace Setting
def bend (p : Setting) (s : ℝ) :=
  p.c + p.a*(s-0.5) + p.b*((s-0.5)*(s-0.5)*(s-0.5))
def poly (p : Setting) (d h E s x : ℝ) :=
  (1-d)*(1-d)*(0.79*d*s+0.94*d*h*E+0.79*d*d*(1.7+h)*E+p.k*(1-s)*x*x-
    x*(0.79*d+p.c+p.a*(s-0.5)+p.b*((s-0.5)*(s-0.5)*(s-0.5))))+
    0.85*(1-d)*d*d*(E*E-E)-x*((1-d-d*E)*(1-d-d*E))
def test (d h E s : ℝ) := (1-d)*(s-d*(1+E))-d*h-d*(1-2*d)*h*(1+E)
def den (p : Setting) (d h E : ℝ) := (1-2*d)*(1-d)+d*(p.top-p.base*h)*E
def yes (p : Setting) (d h E s x : ℝ) :=
   0 ≤ p.poly d h E s x ∨ (0 ≤ test d h E s ∧
     0 ≤ p.den d h E * p.poly d h E s x +
         p.base*(1-2*d)*test d h E s*test d h E s)
def Good (p : Setting) :=
  0 < p.k ∧ 0 < p.a ∧ 0 < p.b ∧ 2*p.c=p.k*p.r ∧ p.r ≥ 0 ∧
    0 < p.top-0.95*p.high ∧
    ∀ (d h E s x : ℝ), p.dmin ≤ d → d ≤ p.dmax → p.low ≤ h → h ≤ p.high → 0 ≤ s → s ≤ 1 →
      0 ≤ x → x ≤ 1-s →
       ((E=0 ∨ 1 ≤ E) → E ≤ 12 → p.yes d h E s x) ∧ 0 ≤ p.poly d h 12 s x
def berry00 (B : Block 5) : Bool :=
  let b := 165
  let a0 := IntWord.const 1
  let a1 := IntWord.aff b 15 (B 2).1 (B 2).2
  let a2 := a0.times (IntWord.const 0x186a0)
  let a3 := a2.bump b 15
  let a4 := a3.minus a1
  let a5 := a4.times a4
  let a6 := IntWord.const 79
  let a7 := a6.times a1
  let a8 := IntWord.aff b 1 (B 4).1 (B 4).2
  let a9 := a7.times a8
  let a10 := IntWord.const 47
  let a11 := a10.times a1
  let a12 := IntWord.aff b 75 (B 1).1 (B 1).2
  let a13 := a11.times a12
  let a14 := IntWord.aff b 5 (B 3).1 (B 3).2
  let a15 := a13.times a14
  let a16 := a9.times (IntWord.const 0xc350)
  let a17 := a16.bump b 75
  let a18 := a17.bump b 5
  let a19 := a15.bump b 1
  let a20 := a18.plus a19
  let a21 := a7.times a1
  let a22 := IntWord.const 17
  let a23 := a22.times (IntWord.const 0x2710)
  let a24 := a23.bump b 75
  let a25 := a24.plus a12
  let a26 := a21.times a25
  let a27 := a26.times a14
  let a28 := a20.times (IntWord.const 0x30d40)
  let a29 := a28.bump b 15
  let a30 := a27.bump b 1
  let a31 := a29.plus a30
  let a32 := IntWord.const 13
  let a33 := a2.bump b 1
  let a34 := a33.minus a8
  let a35 := a32.times a34
  let a36 := IntWord.aff b 150 (B 0).1 (B 0).2
  let a37 := a36.times a34
  let a38 := a35.times a37
  let a39 := a38.times a37
  let a40 := a31.times (IntWord.const 1000)
  let a41 := a40.bump b 150
  let a42 := a41.bump b 150
  let a43 := a42.bump b 1
  let a44 := a43.bump b 1
  let a45 := a39.bump b 75
  let a46 := a45.bump b 15
  let a47 := a46.bump b 15
  let a48 := a47.bump b 5
  let a49 := a44.plus a48
  let a50 := IntWord.const 533
  let a51 := a50.times (IntWord.const 0x2710)
  let a52 := a51.bump b 15
  let a53 := a7.plus a52
  let a54 := IntWord.const 9
  let a55 := IntWord.const 1
  let a56 := a55.times (IntWord.const 0xc350)
  let a57 := a56.bump b 1
  let a58 := a8.minus a57
  let a59 := a54.times a58
  let a60 := a53.bump b 1
  let a61 := a59.times (IntWord.const 20)
  let a62 := a61.bump b 15
  let a63 := a60.plus a62
  let a64 := IntWord.const 241
  let a65 := a58.times a58
  let a66 := a65.times a58
  let a67 := a64.times a66
  let a68 := a63.times (IntWord.const 0x77359400)
  let a69 := a68.bump b 1
  let a70 := a69.bump b 1
  let a71 := a67.bump b 15
  let a72 := a70.plus a71
  let a73 := a37.times a72
  let a74 := a49.times (IntWord.const 20)
  let a75 := a74.bump b 1
  let a76 := a73.bump b 150
  let a77 := a76.bump b 75
  let a78 := a77.bump b 15
  let a79 := a78.bump b 5
  let a80 := a75.minus a79
  let a81 := a5.times a80
  let a82 := IntWord.const 17
  let a83 := a82.times a4
  let a84 := a83.times a1
  let a85 := a84.times a1
  let a86 := a14.times a14
  let a87 := a14.times (IntWord.const 0x186a0)
  let a88 := a87.bump b 5
  let a89 := a86.minus a88
  let a90 := a85.times a89
  let a91 := a81.bump b 5
  let a92 := a90.times (IntWord.const 0x2540be400)
  let a93 := a92.bump b 150
  let a94 := a93.bump b 150
  let a95 := a94.bump b 75
  let a96 := a95.bump b 15
  let a97 := a96.bump b 1
  let a98 := a97.bump b 1
  let a99 := a98.bump b 1
  let a100 := a99.bump b 1
  let a101 := a91.plus a100
  let a102 := a1.times a14
  let a103 := a4.times (IntWord.const 0x186a0)
  let a104 := a103.bump b 5
  let a105 := a104.minus a102
  let a106 := a105.times a105
  let a107 := a37.times a106
  let a108 := a107.times (IntWord.const 0x1e8480)
  let a109 := a108.bump b 150
  let a110 := a109.bump b 75
  let a111 := a110.bump b 15
  let a112 := a111.bump b 15
  let a113 := a112.bump b 1
  let a114 := a113.bump b 1
  let a115 := a114.bump b 1
  let a116 := a101.minus a115
  IntWord.pass b 450 a116
lemma berry00_ok : Proves 5 0x186a0 berry00 (fun u => 0 ≤ (1-u 2)*(1-u 2)*(0.79*u 2*u 4+0.94*u 2*u 1*u 3+0.79*u 2*u 2*(1.7+u 1)*u 3+13*(1-u 4)*(u 0*(1-u 4))*(u 0*(1-u 4))-u 0*(1-u 4)*(0.79*u 2+0.533+1.8*(u 4-0.5)+12.05*((u 4-0.5)*(u 4-0.5)*(u 4-0.5))))+0.85*(1-u 2)*u 2*u 2*(u 3*u 3-u 3)-u 0*(1-u 4)*((1-u 2-u 2*u 3)*(1-u 2-u 2*u 3))) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![150,75,15,5,1]
  let b := 165
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := hr 2
  have p2 := p0.scale 0x186a0
  have p3 := p2.lift 2
  have p4 := p3.sub p1 (by decide +kernel)
  have p5 := p4.mul p4
  have p6 := QR.atom (x:=t) (s:=s) (b:=b) 79 100 0.79 (by norm_num)
  have p7 := p6.mul p1
  have p8 := hr 4
  have p9 := p7.mul p8
  have p10 := QR.atom (x:=t) (s:=s) (b:=b) 47 50 0.94 (by norm_num)
  have p11 := p10.mul p1
  have p12 := hr 1
  have p13 := p11.mul p12
  have p14 := hr 3
  have p15 := p13.mul p14
  have p16 := p9.scale 0xc350
  have p17 := p16.lift 1
  have p18 := p17.lift 3
  have p19 := p15.lift 4
  have p20 := p18.add p19 (by decide +kernel)
  have p21 := p7.mul p1
  have p22 := QR.atom (x:=t) (s:=s) (b:=b) 17 10 1.7 (by norm_num)
  have p23 := p22.scale 0x2710
  have p24 := p23.lift 1
  have p25 := p24.add p12 (by decide +kernel)
  have p26 := p21.mul p25
  have p27 := p26.mul p14
  have p28 := p20.scale 0x30d40
  have p29 := p28.lift 2
  have p30 := p27.lift 4
  have p31 := p29.add p30 (by decide +kernel)
  have p32 := QR.atom (x:=t) (s:=s) (b:=b) 13 1 13 (by norm_num)
  have p33 := p2.lift 4
  have p34 := p33.sub p8 (by decide +kernel)
  have p35 := p32.mul p34
  have p36 := hr 0
  have p37 := p36.mul p34
  have p38 := p35.mul p37
  have p39 := p38.mul p37
  have p40 := p31.scale 1000
  have p41 := p40.lift 0
  have p42 := p41.lift 0
  have p43 := p42.lift 4
  have p44 := p43.lift 4
  have p45 := p39.lift 1
  have p46 := p45.lift 2
  have p47 := p46.lift 2
  have p48 := p47.lift 3
  have p49 := p44.add p48 (by decide +kernel)
  have p50 := QR.atom (x:=t) (s:=s) (b:=b) 533 1000 0.533 (by norm_num)
  have p51 := p50.scale 0x2710
  have p52 := p51.lift 2
  have p53 := p7.add p52 (by decide +kernel)
  have p54 := QR.atom (x:=t) (s:=s) (b:=b) 9 5 1.8 (by norm_num)
  have p55 := QR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p56 := p55.scale 0xc350
  have p57 := p56.lift 4
  have p58 := p8.sub p57 (by decide +kernel)
  have p59 := p54.mul p58
  have p60 := p53.lift 4
  have p61 := p59.scale 20
  have p62 := p61.lift 2
  have p63 := p60.add p62 (by decide +kernel)
  have p64 := QR.atom (x:=t) (s:=s) (b:=b) 241 20 12.05 (by norm_num)
  have p65 := p58.mul p58
  have p66 := p65.mul p58
  have p67 := p64.mul p66
  have p68 := p63.scale 0x77359400
  have p69 := p68.lift 4
  have p70 := p69.lift 4
  have p71 := p67.lift 2
  have p72 := p70.add p71 (by decide +kernel)
  have p73 := p37.mul p72
  have p74 := p49.scale 20
  have p75 := p74.lift 4
  have p76 := p73.lift 0
  have p77 := p76.lift 1
  have p78 := p77.lift 2
  have p79 := p78.lift 3
  have p80 := p75.sub p79 (by decide +kernel)
  have p81 := p5.mul p80
  have p82 := QR.atom (x:=t) (s:=s) (b:=b) 17 20 0.85 (by norm_num)
  have p83 := p82.mul p4
  have p84 := p83.mul p1
  have p85 := p84.mul p1
  have p86 := p14.mul p14
  have p87 := p14.scale 0x186a0
  have p88 := p87.lift 3
  have p89 := p86.sub p88 (by decide +kernel)
  have p90 := p85.mul p89
  have p91 := p81.lift 3
  have p92 := p90.scale 0x2540be400
  have p93 := p92.lift 0
  have p94 := p93.lift 0
  have p95 := p94.lift 1
  have p96 := p95.lift 2
  have p97 := p96.lift 4
  have p98 := p97.lift 4
  have p99 := p98.lift 4
  have p100 := p99.lift 4
  have p101 := p91.add p100 (by decide +kernel)
  have p102 := p1.mul p14
  have p103 := p4.scale 0x186a0
  have p104 := p103.lift 3
  have p105 := p104.sub p102 (by decide +kernel)
  have p106 := p105.mul p105
  have p107 := p37.mul p106
  have p108 := p107.scale 0x1e8480
  have p109 := p108.lift 0
  have p110 := p109.lift 1
  have p111 := p110.lift 2
  have p112 := p111.lift 2
  have p113 := p112.lift 4
  have p114 := p113.lift 4
  have p115 := p114.lift 4
  have p116 := p101.sub p115 (by decide +kernel)
  refine p116.yes (m:=450) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=150) rfl ?_
  refine Grid.next (n:=75) rfl ?_
  refine Grid.next (n:=15) rfl ?_
  refine Grid.next (n:=5) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _
def berry01 (B : Block 5) : Bool :=
  let b := 89
  let a0 := IntWord.const 1
  let a1 := IntWord.aff b 4 (B 2).1 (B 2).2
  let a2 := a0.times (IntWord.const 0x186a0)
  let a3 := a2.bump b 4
  let a4 := a3.minus a1
  let a5 := IntWord.aff b 1 (B 4).1 (B 4).2
  let a6 := IntWord.aff b 2 (B 3).1 (B 3).2
  let a7 := a2.bump b 2
  let a8 := a7.plus a6
  let a9 := a1.times a8
  let a10 := a5.times (IntWord.const 0x186a0)
  let a11 := a10.bump b 4
  let a12 := a11.bump b 2
  let a13 := a9.bump b 1
  let a14 := a12.minus a13
  let a15 := a4.times a14
  let a16 := IntWord.aff b 12 (B 1).1 (B 1).2
  let a17 := a1.times a16
  let a18 := a15.bump b 12
  let a19 := a17.times (IntWord.const 0x186a0)
  let a20 := a19.bump b 4
  let a21 := a20.bump b 2
  let a22 := a21.bump b 1
  let a23 := a18.minus a22
  let a24 := IntWord.const 2
  let a25 := a24.times a1
  let a26 := a3.minus a25
  let a27 := a1.times a26
  let a28 := a27.times a16
  let a29 := a28.times a8
  let a30 := a23.times (IntWord.const 0x186a0)
  let a31 := a29.bump b 1
  let a32 := a30.minus a31
  IntWord.pass b 24 a32
lemma berry01_ok : Proves 5 0x186a0 berry01 (fun u => 0 ≤ (1-u 2)*(u 4-u 2*(1+u 3))-u 2*u 1-u 2*(1-2*u 2)*u 1*(1+u 3)) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![24,12,4,2,1]
  let b := 89
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := hr 2
  have p2 := p0.scale 0x186a0
  have p3 := p2.lift 2
  have p4 := p3.sub p1 (by decide +kernel)
  have p5 := hr 4
  have p6 := hr 3
  have p7 := p2.lift 3
  have p8 := p7.add p6 (by decide +kernel)
  have p9 := p1.mul p8
  have p10 := p5.scale 0x186a0
  have p11 := p10.lift 2
  have p12 := p11.lift 3
  have p13 := p9.lift 4
  have p14 := p12.sub p13 (by decide +kernel)
  have p15 := p4.mul p14
  have p16 := hr 1
  have p17 := p1.mul p16
  have p18 := p15.lift 1
  have p19 := p17.scale 0x186a0
  have p20 := p19.lift 2
  have p21 := p20.lift 3
  have p22 := p21.lift 4
  have p23 := p18.sub p22 (by decide +kernel)
  have p24 := QR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p25 := p24.mul p1
  have p26 := p3.sub p25 (by decide +kernel)
  have p27 := p1.mul p26
  have p28 := p27.mul p16
  have p29 := p28.mul p8
  have p30 := p23.scale 0x186a0
  have p31 := p29.lift 4
  have p32 := p30.sub p31 (by decide +kernel)
  refine p32.yes (m:=24) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=24) rfl ?_
  refine Grid.next (n:=12) rfl ?_
  refine Grid.next (n:=4) rfl ?_
  refine Grid.next (n:=2) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _
def berry02 (B : Block 5) : Bool :=
  let b := 235
  let a0 := IntWord.const 1
  let a1 := IntWord.const 2
  let a2 := IntWord.aff b 20 (B 2).1 (B 2).2
  let a3 := a1.times a2
  let a4 := a0.times (IntWord.const 0x186a0)
  let a5 := a4.bump b 20
  let a6 := a5.minus a3
  let a7 := a5.minus a2
  let a8 := a6.times a7
  let a9 := IntWord.const 67
  let a10 := IntWord.const 19
  let a11 := IntWord.aff b 140 (B 1).1 (B 1).2
  let a12 := a10.times a11
  let a13 := a9.times (IntWord.const 0x4e20)
  let a14 := a13.bump b 140
  let a15 := a14.minus a12
  let a16 := a2.times a15
  let a17 := IntWord.aff b 5 (B 3).1 (B 3).2
  let a18 := a16.times a17
  let a19 := a8.times (IntWord.const 0x1e8480)
  let a20 := a19.bump b 140
  let a21 := a20.bump b 5
  let a22 := a18.bump b 20
  let a23 := a21.plus a22
  let a24 := a7.times a7
  let a25 := IntWord.const 79
  let a26 := a25.times a2
  let a27 := IntWord.aff b 1 (B 4).1 (B 4).2
  let a28 := a26.times a27
  let a29 := IntWord.const 47
  let a30 := a29.times a2
  let a31 := a30.times a11
  let a32 := a31.times a17
  let a33 := a28.times (IntWord.const 0xc350)
  let a34 := a33.bump b 140
  let a35 := a34.bump b 5
  let a36 := a32.bump b 1
  let a37 := a35.plus a36
  let a38 := a26.times a2
  let a39 := IntWord.const 17
  let a40 := a39.times (IntWord.const 0x2710)
  let a41 := a40.bump b 140
  let a42 := a41.plus a11
  let a43 := a38.times a42
  let a44 := a43.times a17
  let a45 := a37.times (IntWord.const 0x30d40)
  let a46 := a45.bump b 20
  let a47 := a44.bump b 1
  let a48 := a46.plus a47
  let a49 := IntWord.const 13
  let a50 := a4.bump b 1
  let a51 := a50.minus a27
  let a52 := a49.times a51
  let a53 := IntWord.aff b 420 (B 0).1 (B 0).2
  let a54 := a53.times a51
  let a55 := a52.times a54
  let a56 := a55.times a54
  let a57 := a48.times (IntWord.const 1000)
  let a58 := a57.bump b 420
  let a59 := a58.bump b 420
  let a60 := a59.bump b 1
  let a61 := a60.bump b 1
  let a62 := a56.bump b 140
  let a63 := a62.bump b 20
  let a64 := a63.bump b 20
  let a65 := a64.bump b 5
  let a66 := a61.plus a65
  let a67 := IntWord.const 533
  let a68 := a67.times (IntWord.const 0x2710)
  let a69 := a68.bump b 20
  let a70 := a26.plus a69
  let a71 := IntWord.const 9
  let a72 := IntWord.const 1
  let a73 := a72.times (IntWord.const 0xc350)
  let a74 := a73.bump b 1
  let a75 := a27.minus a74
  let a76 := a71.times a75
  let a77 := a70.bump b 1
  let a78 := a76.times (IntWord.const 20)
  let a79 := a78.bump b 20
  let a80 := a77.plus a79
  let a81 := IntWord.const 241
  let a82 := a75.times a75
  let a83 := a82.times a75
  let a84 := a81.times a83
  let a85 := a80.times (IntWord.const 0x77359400)
  let a86 := a85.bump b 1
  let a87 := a86.bump b 1
  let a88 := a84.bump b 20
  let a89 := a87.plus a88
  let a90 := a54.times a89
  let a91 := a66.times (IntWord.const 20)
  let a92 := a91.bump b 1
  let a93 := a90.bump b 420
  let a94 := a93.bump b 140
  let a95 := a94.bump b 20
  let a96 := a95.bump b 5
  let a97 := a92.minus a96
  let a98 := a24.times a97
  let a99 := IntWord.const 17
  let a100 := a99.times a7
  let a101 := a100.times a2
  let a102 := a101.times a2
  let a103 := a17.times a17
  let a104 := a17.times (IntWord.const 0x186a0)
  let a105 := a104.bump b 5
  let a106 := a103.minus a105
  let a107 := a102.times a106
  let a108 := a98.bump b 5
  let a109 := a107.times (IntWord.const 0x2540be400)
  let a110 := a109.bump b 420
  let a111 := a110.bump b 420
  let a112 := a111.bump b 140
  let a113 := a112.bump b 20
  let a114 := a113.bump b 1
  let a115 := a114.bump b 1
  let a116 := a115.bump b 1
  let a117 := a116.bump b 1
  let a118 := a108.plus a117
  let a119 := a2.times a17
  let a120 := a7.times (IntWord.const 0x186a0)
  let a121 := a120.bump b 5
  let a122 := a121.minus a119
  let a123 := a122.times a122
  let a124 := a54.times a123
  let a125 := a124.times (IntWord.const 0x1e8480)
  let a126 := a125.bump b 420
  let a127 := a126.bump b 140
  let a128 := a127.bump b 20
  let a129 := a128.bump b 20
  let a130 := a129.bump b 1
  let a131 := a130.bump b 1
  let a132 := a131.bump b 1
  let a133 := a118.minus a132
  let a134 := a23.times a133
  let a135 := a10.times a6
  let a136 := a4.bump b 5
  let a137 := a136.plus a17
  let a138 := a2.times a137
  let a139 := a27.times (IntWord.const 0x186a0)
  let a140 := a139.bump b 20
  let a141 := a140.bump b 5
  let a142 := a138.bump b 1
  let a143 := a141.minus a142
  let a144 := a7.times a143
  let a145 := a2.times a11
  let a146 := a144.bump b 140
  let a147 := a145.times (IntWord.const 0x186a0)
  let a148 := a147.bump b 20
  let a149 := a148.bump b 5
  let a150 := a149.bump b 1
  let a151 := a146.minus a150
  let a152 := a2.times a6
  let a153 := a152.times a11
  let a154 := a153.times a137
  let a155 := a151.times (IntWord.const 0x186a0)
  let a156 := a154.bump b 1
  let a157 := a155.minus a156
  let a158 := a135.times a157
  let a159 := a158.times a157
  let a160 := a159.times (IntWord.const 0x1e8480)
  let a161 := a160.bump b 420
  let a162 := a161.bump b 420
  let a163 := a162.bump b 20
  let a164 := a163.bump b 5
  let a165 := a164.bump b 1
  let a166 := a165.bump b 1
  let a167 := a134.plus a166
  IntWord.pass b 0x4ec a167
lemma berry02_ok : Proves 5 0x186a0 berry02 (fun u => 0 ≤ ((1-2*u 2)*(1-u 2)+u 2*(0.67-0.95*u 1)*u 3)*((1-u 2)*(1-u 2)*(0.79*u 2*u 4+0.94*u 2*u 1*u 3+0.79*u 2*u 2*(1.7+u 1)*u 3+13*(1-u 4)*(u 0*(1-u 4))*(u 0*(1-u 4))-u 0*(1-u 4)*(0.79*u 2+0.533+1.8*(u 4-0.5)+12.05*((u 4-0.5)*(u 4-0.5)*(u 4-0.5))))+0.85*(1-u 2)*u 2*u 2*(u 3*u 3-u 3)-u 0*(1-u 4)*((1-u 2-u 2*u 3)*(1-u 2-u 2*u 3)))+0.95*(1-2*u 2)*((1-u 2)*(u 4-u 2*(1+u 3))-u 2*u 1-u 2*(1-2*u 2)*u 1*(1+u 3))*((1-u 2)*(u 4-u 2*(1+u 3))-u 2*u 1-u 2*(1-2*u 2)*u 1*(1+u 3))) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![420,140,20,5,1]
  let b := 235
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := QR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p2 := hr 2
  have p3 := p1.mul p2
  have p4 := p0.scale 0x186a0
  have p5 := p4.lift 2
  have p6 := p5.sub p3 (by decide +kernel)
  have p7 := p5.sub p2 (by decide +kernel)
  have p8 := p6.mul p7
  have p9 := QR.atom (x:=t) (s:=s) (b:=b) 67 100 0.67 (by norm_num)
  have p10 := QR.atom (x:=t) (s:=s) (b:=b) 19 20 0.95 (by norm_num)
  have p11 := hr 1
  have p12 := p10.mul p11
  have p13 := p9.scale 0x4e20
  have p14 := p13.lift 1
  have p15 := p14.sub p12 (by decide +kernel)
  have p16 := p2.mul p15
  have p17 := hr 3
  have p18 := p16.mul p17
  have p19 := p8.scale 0x1e8480
  have p20 := p19.lift 1
  have p21 := p20.lift 3
  have p22 := p18.lift 2
  have p23 := p21.add p22 (by decide +kernel)
  have p24 := p7.mul p7
  have p25 := QR.atom (x:=t) (s:=s) (b:=b) 79 100 0.79 (by norm_num)
  have p26 := p25.mul p2
  have p27 := hr 4
  have p28 := p26.mul p27
  have p29 := QR.atom (x:=t) (s:=s) (b:=b) 47 50 0.94 (by norm_num)
  have p30 := p29.mul p2
  have p31 := p30.mul p11
  have p32 := p31.mul p17
  have p33 := p28.scale 0xc350
  have p34 := p33.lift 1
  have p35 := p34.lift 3
  have p36 := p32.lift 4
  have p37 := p35.add p36 (by decide +kernel)
  have p38 := p26.mul p2
  have p39 := QR.atom (x:=t) (s:=s) (b:=b) 17 10 1.7 (by norm_num)
  have p40 := p39.scale 0x2710
  have p41 := p40.lift 1
  have p42 := p41.add p11 (by decide +kernel)
  have p43 := p38.mul p42
  have p44 := p43.mul p17
  have p45 := p37.scale 0x30d40
  have p46 := p45.lift 2
  have p47 := p44.lift 4
  have p48 := p46.add p47 (by decide +kernel)
  have p49 := QR.atom (x:=t) (s:=s) (b:=b) 13 1 13 (by norm_num)
  have p50 := p4.lift 4
  have p51 := p50.sub p27 (by decide +kernel)
  have p52 := p49.mul p51
  have p53 := hr 0
  have p54 := p53.mul p51
  have p55 := p52.mul p54
  have p56 := p55.mul p54
  have p57 := p48.scale 1000
  have p58 := p57.lift 0
  have p59 := p58.lift 0
  have p60 := p59.lift 4
  have p61 := p60.lift 4
  have p62 := p56.lift 1
  have p63 := p62.lift 2
  have p64 := p63.lift 2
  have p65 := p64.lift 3
  have p66 := p61.add p65 (by decide +kernel)
  have p67 := QR.atom (x:=t) (s:=s) (b:=b) 533 1000 0.533 (by norm_num)
  have p68 := p67.scale 0x2710
  have p69 := p68.lift 2
  have p70 := p26.add p69 (by decide +kernel)
  have p71 := QR.atom (x:=t) (s:=s) (b:=b) 9 5 1.8 (by norm_num)
  have p72 := QR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p73 := p72.scale 0xc350
  have p74 := p73.lift 4
  have p75 := p27.sub p74 (by decide +kernel)
  have p76 := p71.mul p75
  have p77 := p70.lift 4
  have p78 := p76.scale 20
  have p79 := p78.lift 2
  have p80 := p77.add p79 (by decide +kernel)
  have p81 := QR.atom (x:=t) (s:=s) (b:=b) 241 20 12.05 (by norm_num)
  have p82 := p75.mul p75
  have p83 := p82.mul p75
  have p84 := p81.mul p83
  have p85 := p80.scale 0x77359400
  have p86 := p85.lift 4
  have p87 := p86.lift 4
  have p88 := p84.lift 2
  have p89 := p87.add p88 (by decide +kernel)
  have p90 := p54.mul p89
  have p91 := p66.scale 20
  have p92 := p91.lift 4
  have p93 := p90.lift 0
  have p94 := p93.lift 1
  have p95 := p94.lift 2
  have p96 := p95.lift 3
  have p97 := p92.sub p96 (by decide +kernel)
  have p98 := p24.mul p97
  have p99 := QR.atom (x:=t) (s:=s) (b:=b) 17 20 0.85 (by norm_num)
  have p100 := p99.mul p7
  have p101 := p100.mul p2
  have p102 := p101.mul p2
  have p103 := p17.mul p17
  have p104 := p17.scale 0x186a0
  have p105 := p104.lift 3
  have p106 := p103.sub p105 (by decide +kernel)
  have p107 := p102.mul p106
  have p108 := p98.lift 3
  have p109 := p107.scale 0x2540be400
  have p110 := p109.lift 0
  have p111 := p110.lift 0
  have p112 := p111.lift 1
  have p113 := p112.lift 2
  have p114 := p113.lift 4
  have p115 := p114.lift 4
  have p116 := p115.lift 4
  have p117 := p116.lift 4
  have p118 := p108.add p117 (by decide +kernel)
  have p119 := p2.mul p17
  have p120 := p7.scale 0x186a0
  have p121 := p120.lift 3
  have p122 := p121.sub p119 (by decide +kernel)
  have p123 := p122.mul p122
  have p124 := p54.mul p123
  have p125 := p124.scale 0x1e8480
  have p126 := p125.lift 0
  have p127 := p126.lift 1
  have p128 := p127.lift 2
  have p129 := p128.lift 2
  have p130 := p129.lift 4
  have p131 := p130.lift 4
  have p132 := p131.lift 4
  have p133 := p118.sub p132 (by decide +kernel)
  have p134 := p23.mul p133
  have p135 := p10.mul p6
  have p136 := p4.lift 3
  have p137 := p136.add p17 (by decide +kernel)
  have p138 := p2.mul p137
  have p139 := p27.scale 0x186a0
  have p140 := p139.lift 2
  have p141 := p140.lift 3
  have p142 := p138.lift 4
  have p143 := p141.sub p142 (by decide +kernel)
  have p144 := p7.mul p143
  have p145 := p2.mul p11
  have p146 := p144.lift 1
  have p147 := p145.scale 0x186a0
  have p148 := p147.lift 2
  have p149 := p148.lift 3
  have p150 := p149.lift 4
  have p151 := p146.sub p150 (by decide +kernel)
  have p152 := p2.mul p6
  have p153 := p152.mul p11
  have p154 := p153.mul p137
  have p155 := p151.scale 0x186a0
  have p156 := p154.lift 4
  have p157 := p155.sub p156 (by decide +kernel)
  have p158 := p135.mul p157
  have p159 := p158.mul p157
  have p160 := p159.scale 0x1e8480
  have p161 := p160.lift 0
  have p162 := p161.lift 0
  have p163 := p162.lift 2
  have p164 := p163.lift 3
  have p165 := p164.lift 4
  have p166 := p165.lift 4
  have p167 := p134.add p166 (by decide +kernel)
  refine p167.yes (m:=0x4ec) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=420) rfl ?_
  refine Grid.next (n:=140) rfl ?_
  refine Grid.next (n:=20) rfl ?_
  refine Grid.next (n:=5) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _
def check0 (B : Block 5) (n : ℕ) :=
  if n=0 then berry00 B else berry01 B && berry02 B
lemma sound0 (u : Fin 5 → ℝ) (B : Block 5) (n : ℕ) (h : Inside 0x186a0 B u)
    (ok : check0 B n = true) : yes field0 (u 2) (u 1) (u 3) (u 4) (u 0*(1-u 4)) := by
  unfold check0 at ok
  split at ok
  · exact Or.inl (berry00_ok u B h ok)
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
  exact Or.inr ⟨berry01_ok u B h a,berry02_ok u B h b⟩
def tree00 : Tree 5 :=
  (Bits.readTree 16 0x4210800028030d40801b0061a80803380927c2c2108420000a00dbbaa006c00f424b000050013fb380002800c350c20000a0030d42006c010360402560124f8a02b80061a82031a00c35030840001400493c610000500124f10036005573584000140155cd400d80055ece0000a01c5e8500005000c35184000140030d4400d8030a20806f80061a86100005000c35180061a8800e801e84ac20000a00186a3000c351001d003d095007f00157b384000140030d4400d8030a20806300061a8406e00124f96108000280061a8c20000a00186a2006c018510508000280061a8c20000a00186a2006c0185104013000927ca02b80030d42031a0027f6708420000a00186a308000280061a8801b0009fd9c00014010360803240124f9403e80061a8404ac0206c0a00186a3000c351001d00c288280061a8c0030d440074030a2080198004fecc03e00061a84000200493eb000c35180061a8800e8009fd9c000140103608025c0061a84000200493ea01e00103604000100186a5029a0030d4509a90030d4109d50061a810a010061a850beb00c35010c1700c3505)
lemma checked00 : tree00.run check0 ![(0,0x186a0),(0,0x10360),(0x10fb,0x16fb),(0,0),(0,0x186a0)] = true := by decide +kernel
def tree01 : Tree 5 :=
  (.fork 4 0xc350
    (.fork 0 0xc350
      (.fork 3 0x9eb10
        (.fork 4 0x61a8
          (.fork 0 0x61a8
            (.fork 3 0x5b8d8
              (.fork 0 0x30d4
                (.fork 4 0x30d4
                  (.fork 1 0x81b0
                    (.fork 3 0x39fbc (.fork 0 0x186a (.leaf 0) (.leaf 0)) (.leaf 0))
                    (.leaf 0))
                  (.fork 1 0x81b0
                    (.fork 3 0x39fbc
                      (.fork 2 0x13fb
                        (.fork 4 0x493e
                          (.fork 0 0x186a
                            (.fork 1 0x40d8
                              (.fork 3 0x2932e (.fork 0 0xc35 (.leaf 0) (.leaf 0)) (.leaf 0))
                              (.leaf 0))
                            (.leaf 0))
                          (.fork 1 0x40d8
                            (.fork 3 0x2932e
                              (.fork 0 0x186a (.leaf 1) (.leaf 1))
                              (.fork 2 0x127b
                                (.fork 4 0x5573
                                  (.fork 0 0x186a (.fork 1 0x206c (.leaf 1) (.leaf 0)) (.leaf 0))
                                  (.fork 0 0x186a (.leaf 1) (.leaf 1)))
                                (.fork 0 0x186a (.fork 4 0x5573 (.leaf 0) (.leaf 1)) (.leaf 0))))
                            (.fork 0 0x186a
                              (.fork 3 0x2932e (.fork 2 0x127b (.leaf 1) (.leaf 0)) (.leaf 0))
                              (.leaf 0))))
                        (.fork 4 0x493e
                          (.fork 0 0x186a
                            (.fork 1 0x40d8
                              (.fork 3 0x2932e (.fork 0 0xc35 (.leaf 0) (.leaf 0)) (.leaf 0))
                              (.leaf 0))
                            (.leaf 0))
                          (.fork 1 0x40d8
                            (.fork 3 0x2932e
                              (.fork 2 0x157b
                                (.fork 0 0x186a (.leaf 1) (.leaf 1))
                                (.fork 4 0x5573
                                  (.fork 0 0x186a (.fork 1 0x206c (.leaf 1) (.leaf 0)) (.leaf 0))
                                  (.fork 0 0x186a (.leaf 1) (.leaf 1))))
                              (.fork 0 0x186a (.leaf 0) (.leaf 0)))
                            (.fork 0 0x186a (.leaf 0) (.leaf 0)))))
                      (.fork 0 0x186a (.leaf 0) (.leaf 0)))
                    (.fork 3 0x39fbc (.fork 0 0x186a (.leaf 0) (.leaf 0)) (.leaf 0))))
                (.leaf 0))
              (.fork 0 0x30d4 (.leaf 0) (.leaf 0)))
            (.leaf 0))
          (.fork 3 0x5b8d8
            (.fork 4 0x927c
              (.fork 0 0x61a8
                (.fork 1 0x81b0
                  (.fork 3 0x39fbc
                    (.fork 2 0x13fb
                      (.fork 0 0x30d4 (.fork 0 0x186a (.leaf 1) (.leaf 1)) (.leaf 1))
                      (.fork 4 0x7a12
                        (.fork 1 0x40d8
                          (.fork 0 0x30d4 (.fork 0 0x186a (.leaf 1) (.leaf 1)) (.leaf 1))
                          (.fork 0 0x30d4
                            (.fork 4 0x6ddd
                              (.fork 3 0x2932e (.fork 0 0x186a (.leaf 1) (.leaf 1)) (.fork 0 0x186a (.leaf 0) (.leaf 0)))
                              (.leaf 1))
                            (.leaf 0)))
                        (.fork 0 0x30d4 (.leaf 1) (.leaf 1))))
                    (.fork 2 0x13fb
                      (.fork 4 0x7a12
                        (.fork 0 0x30d4
                          (.fork 1 0x40d8
                            (.fork 3 0x4ac4a (.fork 0 0x186a (.leaf 1) (.leaf 1)) (.fork 0 0x186a (.leaf 0) (.leaf 0)))
                            (.fork 0 0x186a (.leaf 0) (.leaf 0)))
                          (.leaf 0))
                        (.fork 1 0x40d8
                          (.fork 0 0x30d4 (.leaf 1) (.leaf 1))
                          (.fork 0 0x30d4 (.fork 3 0x4ac4a (.leaf 1) (.leaf 0)) (.leaf 0))))
                      (.fork 4 0x7a12
                        (.fork 0 0x30d4 (.fork 0 0x186a (.leaf 0) (.leaf 0)) (.leaf 0))
                        (.fork 1 0x40d8
                          (.fork 0 0x30d4
                            (.fork 3 0x4ac4a (.leaf 1) (.leaf 0))
                            (.fork 3 0x4ac4a (.leaf 1) (.leaf 0)))
                          (.fork 0 0x30d4 (.leaf 0) (.leaf 0))))))
                  (.fork 3 0x39fbc
                    (.fork 2 0x13fb
                      (.fork 4 0x7a12
                        (.fork 0 0x30d4
                          (.fork 1 0xc288
                            (.fork 4 0x6ddd
                              (.fork 0 0x186a (.leaf 0) (.fork 3 0x2932e (.leaf 1) (.leaf 0)))
                              (.leaf 1))
                            (.fork 3 0x2932e (.fork 2 0x127b (.leaf 1) (.fork 0 0x186a (.leaf 0) (.leaf 0))) (.leaf 0)))
                          (.leaf 0))
                        (.fork 1 0xc288
                          (.fork 0 0x30d4 (.leaf 1) (.leaf 1))
                          (.fork 0 0x30d4
                            (.fork 3 0x2932e (.leaf 1) (.leaf 0))
                            (.fork 3 0x2932e (.leaf 1) (.leaf 0)))))
                      (.fork 4 0x7a12
                        (.fork 0 0x30d4
                          (.fork 3 0x2932e
                            (.fork 0 0x186a (.leaf 0) (.fork 1 0xc288 (.fork 2 0x157b (.leaf 1) (.leaf 0)) (.leaf 0)))
                            (.leaf 0))
                          (.leaf 0))
                        (.fork 1 0xc288
                          (.fork 0 0x30d4
                            (.fork 3 0x2932e (.leaf 1) (.leaf 0))
                            (.fork 3 0x2932e (.leaf 1) (.leaf 0)))
                          (.fork 0 0x30d4
                            (.fork 3 0x2932e (.leaf 1) (.leaf 0))
                            (.fork 3 0x2932e (.leaf 1) (.leaf 0))))))
                    (.fork 0 0x30d4 (.leaf 0) (.leaf 0))))
                (.leaf 0))
              (.fork 1 0x81b0
                (.fork 0 0x61a8
                  (.fork 4 0xaae6
                    (.fork 3 0x39fbc
                      (.fork 0 0x30d4 (.leaf 1) (.leaf 1))
                      (.fork 2 0x13fb
                        (.fork 0 0x30d4 (.leaf 1) (.leaf 1))
                        (.fork 1 0x40d8
                          (.fork 0 0x30d4 (.leaf 1) (.leaf 1))
                          (.fork 0 0x30d4 (.leaf 0) (.fork 3 0x4ac4a (.leaf 1) (.leaf 0))))))
                    (.leaf 1))
                  (.fork 3 0x39fbc (.leaf 1) (.fork 2 0x13fb (.leaf 1) (.fork 4 0xaae6 (.leaf 0) (.leaf 1)))))
                (.fork 0 0x61a8
                  (.fork 3 0x39fbc
                    (.fork 0 0x30d4 (.leaf 1) (.leaf 1))
                    (.fork 0 0x30d4 (.leaf 0) (.fork 2 0x13fb (.fork 4 0xaae6 (.leaf 0) (.leaf 1)) (.leaf 0))))
                  (.fork 3 0x39fbc (.leaf 1) (.fork 2 0x13fb (.fork 4 0xaae6 (.leaf 0) (.leaf 1)) (.leaf 0))))))
            (.fork 4 0x927c
              (.fork 0 0x61a8 (.fork 0 0x30d4 (.leaf 0) (.leaf 0)) (.leaf 0))
              (.fork 1 0x81b0
                (.fork 0 0x61a8
                  (.fork 3 0x7d1f4
                    (.fork 2 0x13fb
                      (.fork 4 0xaae6
                        (.fork 1 0x40d8
                          (.fork 0 0x30d4 (.leaf 1) (.leaf 1))
                          (.fork 0 0x30d4 (.leaf 0) (.leaf 0)))
                        (.leaf 1))
                      (.fork 1 0x40d8
                        (.fork 4 0xaae6 (.fork 0 0x30d4 (.leaf 0) (.leaf 0)) (.leaf 1))
                        (.leaf 0)))
                    (.fork 0 0x30d4 (.leaf 0) (.leaf 0)))
                  (.fork 3 0x7d1f4 (.fork 2 0x13fb (.fork 4 0xaae6 (.leaf 0) (.leaf 1)) (.leaf 0)) (.leaf 0)))
                (.fork 0 0x61a8 (.leaf 0) (.leaf 0))))))
        (.fork 0 0x61a8 (.leaf 0) (.leaf 0)))
      (.leaf 0))
    (.fork 3 0x9eb10
      (.fork 4 0x124f8
        (.fork 0 0xc350
          (.fork 3 0x5b8d8
            (.fork 0 0x61a8 (.leaf 1) (.leaf 1))
            (.fork 4 0xf424
              (.fork 1 0x81b0
                (.fork 0 0x61a8
                  (.fork 3 0x7d1f4 (.leaf 1) (.fork 2 0x13fb (.fork 1 0x40d8 (.leaf 1) (.leaf 0)) (.leaf 0)))
                  (.fork 3 0x7d1f4
                    (.leaf 1)
                    (.fork 2 0x13fb
                      (.fork 4 0xdbba (.fork 1 0x40d8 (.leaf 1) (.leaf 0)) (.leaf 1))
                      (.fork 4 0xdbba (.leaf 0) (.fork 1 0x40d8 (.leaf 1) (.leaf 0))))))
                (.fork 0 0x61a8
                  (.leaf 0)
                  (.fork 3 0x7d1f4 (.fork 2 0x13fb (.fork 4 0xdbba (.leaf 0) (.leaf 1)) (.leaf 0)) (.leaf 0))))
              (.fork 1 0x81b0
                (.leaf 1)
                (.fork 0 0x61a8
                  (.fork 3 0x7d1f4 (.fork 2 0x13fb (.leaf 1) (.leaf 0)) (.leaf 0))
                  (.fork 3 0x7d1f4
                    (.fork 2 0x13fb
                      (.leaf 1)
                      (.fork 4 0x10c8e (.fork 1 0xc288 (.leaf 1) (.leaf 0)) (.leaf 1)))
                    (.fork 2 0x13fb (.fork 1 0xc288 (.leaf 1) (.leaf 0)) (.leaf 0)))))))
          (.fork 3 0x5b8d8
            (.leaf 1)
            (.fork 4 0xf424
              (.fork 0 0x124f8
                (.fork 4 0xdbba
                  (.leaf 0)
                  (.fork 1 0x81b0
                    (.fork 3 0x7d1f4 (.leaf 1) (.fork 2 0x13fb (.leaf 1) (.leaf 0)))
                    (.fork 3 0x7d1f4 (.fork 2 0x13fb (.leaf 1) (.leaf 0)) (.leaf 0))))
                (.leaf 0))
              (.fork 1 0x81b0
                (.leaf 1)
                (.fork 0 0x124f8
                  (.fork 3 0x7d1f4
                    (.fork 2 0x13fb
                      (.leaf 1)
                      (.fork 4 0x10c8e
                        (.fork 1 0xc288 (.leaf 1) (.fork 3 0x6c566 (.leaf 1) (.leaf 0)))
                        (.leaf 1)))
                    (.fork 2 0x13fb
                      (.fork 4 0x10c8e (.fork 1 0xc288 (.leaf 1) (.leaf 0)) (.leaf 1))
                      (.fork 4 0x10c8e (.leaf 0) (.fork 1 0xc288 (.leaf 1) (.leaf 0)))))
                  (.fork 3 0x7d1f4
                    (.fork 2 0x13fb
                      (.leaf 1)
                      (.fork 4 0x10c8e (.fork 1 0xc288 (.leaf 1) (.leaf 0)) (.leaf 1)))
                    (.fork 2 0x13fb
                      (.fork 4 0x10c8e (.fork 1 0xc288 (.leaf 1) (.leaf 0)) (.leaf 1))
                      (.fork 4 0x10c8e
                        (.leaf 0)
                        (.fork 1 0xc288
                          (.leaf 1)
                          (.fork 0 0x155cc
                            (.leaf 0)
                            (.fork 3 0x8de82 (.fork 2 0x157b (.leaf 1) (.leaf 0)) (.leaf 0))))))))))))
        (.fork 4 0x155cc
          (.fork 0 0xc350
            (.fork 3 0x5b8d8
              (.leaf 1)
              (.fork 1 0x81b0
                (.leaf 1)
                (.fork 3 0x7d1f4 (.leaf 1) (.fork 2 0x13fb (.leaf 1) (.leaf 0)))))
            (.fork 3 0x5b8d8
              (.fork 0 0x124f8
                (.leaf 1)
                (.fork 4 0x13d62 (.fork 3 0x39fbc (.leaf 1) (.leaf 1)) (.leaf 1)))
              (.fork 4 0x13d62
                (.fork 3 0x7d1f4
                  (.leaf 1)
                  (.fork 1 0x81b0
                    (.leaf 1)
                    (.fork 2 0x13fb
                      (.leaf 1)
                      (.fork 1 0xc288
                        (.leaf 1)
                        (.fork 3 0x8de82 (.leaf 1) (.fork 0 0x124f8 (.leaf 0) (.fork 2 0x157b (.leaf 1) (.leaf 0))))))))
                (.leaf 1))))
          (.leaf 1)))
      (.fork 4 0x124f8
        (.fork 0 0xc350
          (.fork 3 0xe1d48
            (.fork 1 0x81b0
              (.fork 0 0x61a8
                (.leaf 0)
                (.fork 4 0xf424
                  (.fork 0 0x927c (.leaf 0) (.leaf 0))
                  (.fork 3 0xc042c
                    (.fork 2 0x13fb (.leaf 1) (.fork 1 0x40d8 (.leaf 1) (.leaf 0)))
                    (.fork 2 0x13fb (.fork 1 0x40d8 (.leaf 1) (.leaf 0)) (.leaf 0)))))
              (.leaf 0))
            (.leaf 0))
          (.fork 4 0xf424
            (.leaf 0)
            (.fork 3 0xe1d48
              (.fork 1 0x81b0
                (.fork 0 0x124f8
                  (.fork 3 0xc042c
                    (.fork 2 0x13fb
                      (.leaf 1)
                      (.fork 4 0x10c8e
                        (.leaf 0)
                        (.fork 1 0x40d8 (.leaf 1) (.fork 3 0xaf79e (.leaf 1) (.leaf 0)))))
                    (.fork 2 0x13fb (.fork 1 0x40d8 (.leaf 1) (.leaf 0)) (.leaf 0)))
                  (.fork 3 0xc042c
                    (.fork 2 0x13fb
                      (.leaf 1)
                      (.fork 4 0x10c8e
                        (.leaf 0)
                        (.fork 1 0x40d8 (.leaf 1) (.fork 3 0xaf79e (.leaf 1) (.leaf 0)))))
                    (.fork 4 0x10c8e
                      (.leaf 0)
                      (.fork 2 0x13fb
                        (.fork 1 0x40d8 (.leaf 1) (.fork 3 0xd10ba (.leaf 1) (.leaf 0)))
                        (.fork 0 0x155cc (.leaf 0) (.leaf 0))))))
                (.fork 3 0xc042c
                  (.fork 2 0x13fb
                    (.fork 4 0x10c8e
                      (.leaf 0)
                      (.fork 1 0xc288 (.fork 3 0xaf79e (.leaf 1) (.leaf 0)) (.leaf 0)))
                    (.leaf 0))
                  (.leaf 0)))
              (.fork 1 0x81b0
                (.fork 0 0x124f8
                  (.leaf 0)
                  (.fork 3 0x103664
                    (.fork 2 0x13fb
                      (.fork 4 0x10c8e
                        (.leaf 0)
                        (.fork 1 0x40d8 (.fork 3 0xf29d6 (.leaf 1) (.leaf 0)) (.leaf 0)))
                      (.leaf 0))
                    (.leaf 0)))
                (.leaf 0)))))
        (.fork 0 0xc350
          (.fork 3 0xe1d48
            (.fork 1 0x81b0
              (.fork 4 0x155cc
                (.fork 0 0x61a8
                  (.leaf 0)
                  (.fork 3 0xc042c (.leaf 1) (.fork 2 0x13fb (.leaf 1) (.leaf 0))))
                (.leaf 1))
              (.leaf 0))
            (.leaf 0))
          (.fork 3 0xe1d48
            (.fork 4 0x155cc
              (.fork 1 0x81b0
                (.fork 4 0x13d62
                  (.fork 3 0xc042c
                    (.leaf 1)
                    (.fork 2 0x13fb
                      (.leaf 1)
                      (.fork 1 0x40d8
                        (.leaf 1)
                        (.fork 0 0x124f8
                          (.leaf 0)
                          (.fork 0 0x155cc
                            (.leaf 0)
                            (.fork 3 0xd10ba (.fork 2 0x157b (.leaf 1) (.leaf 0)) (.leaf 0)))))))
                  (.leaf 1))
                (.fork 0 0x124f8
                  (.fork 3 0xc042c (.fork 2 0x13fb (.fork 1 0xc288 (.leaf 1) (.leaf 0)) (.leaf 0)) (.leaf 0))
                  (.fork 3 0xc042c
                    (.fork 2 0x13fb
                      (.fork 4 0x13d62
                        (.fork 1 0xc288
                          (.leaf 1)
                          (.fork 3 0xaf79e (.leaf 1) (.fork 2 0x127b (.leaf 1) (.leaf 0))))
                        (.leaf 1))
                      (.fork 1 0xc288 (.fork 3 0xaf79e (.leaf 1) (.leaf 0)) (.leaf 0)))
                    (.fork 2 0x13fb (.fork 1 0xc288 (.fork 2 0x127b (.leaf 1) (.leaf 0)) (.leaf 0)) (.leaf 0)))))
              (.fork 1 0x81b0
                (.leaf 1)
                (.fork 4 0x16e36
                  (.fork 0 0x124f8
                    (.fork 3 0xc042c (.fork 2 0x13fb (.leaf 1) (.leaf 0)) (.leaf 0))
                    (.fork 3 0xc042c
                      (.fork 2 0x13fb (.leaf 1) (.fork 1 0xc288 (.leaf 1) (.leaf 0)))
                      (.fork 2 0x13fb (.fork 1 0xc288 (.leaf 1) (.leaf 0)) (.leaf 0))))
                  (.leaf 0))))
            (.fork 1 0x81b0
              (.fork 4 0x155cc
                (.fork 0 0x124f8
                  (.fork 3 0x103664 (.fork 2 0x13fb (.fork 1 0x40d8 (.leaf 1) (.leaf 0)) (.leaf 0)) (.leaf 0))
                  (.fork 3 0x103664
                    (.fork 2 0x13fb
                      (.fork 4 0x13d62 (.fork 1 0x40d8 (.leaf 1) (.fork 2 0x127b (.leaf 1) (.leaf 0))) (.leaf 1))
                      (.fork 4 0x13d62 (.leaf 0) (.fork 1 0x40d8 (.leaf 1) (.leaf 0))))
                    (.fork 2 0x13fb (.fork 1 0x40d8 (.fork 2 0x127b (.leaf 1) (.leaf 0)) (.leaf 0)) (.leaf 0))))
                (.fork 2 0x13fb
                  (.fork 3 0x103664 (.leaf 1) (.fork 1 0x40d8 (.leaf 1) (.leaf 0)))
                  (.leaf 0)))
              (.leaf 0)))))))
lemma checked01 : tree01.run check0 ![(0,0x186a0),(0,0x10360),(0x10fb,0x16fb),(0x186a0,0x124f80),(0,0x186a0)] = true := by decide +kernel
def tree02 : Tree 5 :=
  (Bits.readTree 3 0x4055731400020249f0a000100c3505)
lemma checked02 : tree02.run (fun B _ => berry00 B) ![(0,0x186a0),(0,0x10360),(0x10fb,0x16fb),(0x124f80,0x124f80),(0,0x186a0)] = true := by decide +kernel
theorem good0 : Good field0 := by
  refine ⟨by norm_num [field0],by norm_num [field0],by norm_num [field0],by norm_num [field0],
    by norm_num [field0],by norm_num [field0],?_⟩
  intro d h E s x ld ud nh uh ns us nx ux
  obtain ⟨t,⟨nt,ut⟩,ht⟩ := affine_unit (u:=0) (v:=1-s) (y:=x) ⟨nx,ux⟩
  rw [show x=t*(1-s) by linarith only [ht]]
  norm_num [field0] at ld ud nh uh
  constructor
  · intro e ue
    rcases e with rfl|e
    · have ok : Inside 0x186a0 ![(0,0x186a0),(0,0x10360),(0x10fb,0x16fb),(0,0),(0,0x186a0)] ![t,h,d,0,s] := by
        intro i;fin_cases i <;> norm_num <;> constructor <;> linarith only [nt,ut,ld,ud,nh,uh,ns,us]
      exact Tree.good (P:=fun u => yes field0 (u 2) (u 1) (u 3) (u 4) (u 0*(1-u 4)))
        sound0 _ ok checked00
    have ok : Inside 0x186a0 ![(0,0x186a0),(0,0x10360),(0x10fb,0x16fb),(0x186a0,0x124f80),(0,0x186a0)] ![t,h,d,E,s] := by
      intro i;fin_cases i <;> norm_num <;> constructor <;> linarith only [nt,ut,ld,ud,nh,uh,ns,us,e,ue]
    exact Tree.good (P:=fun u => yes field0 (u 2) (u 1) (u 3) (u 4) (u 0*(1-u 4)))
      sound0 _ ok checked01
  have ok : Inside 0x186a0 ![(0,0x186a0),(0,0x10360),(0x10fb,0x16fb),(0x124f80,0x124f80),(0,0x186a0)] ![t,h,d,12,s] := by
    intro i;fin_cases i <;> norm_num <;> constructor <;> linarith only [nt,ut,ld,ud,nh,uh,ns,us]
  exact Tree.good (P:=fun u => 0 ≤ poly field0 (u 2) (u 1) (u 3) (u 4) (u 0*(1-u 4)))
    (f:=fun B _ => berry00 B) (fun u B _ h => berry00_ok u B h) _ ok checked02
def berry10 (B : Block 5) : Bool :=
  let b := 166
  let a0 := IntWord.const 1
  let a1 := IntWord.aff b 15 (B 2).1 (B 2).2
  let a2 := a0.times (IntWord.const 0x186a0)
  let a3 := a2.bump b 15
  let a4 := a3.minus a1
  let a5 := a4.times a4
  let a6 := IntWord.const 79
  let a7 := a6.times a1
  let a8 := IntWord.aff b 1 (B 4).1 (B 4).2
  let a9 := a7.times a8
  let a10 := IntWord.const 47
  let a11 := a10.times a1
  let a12 := IntWord.aff b 75 (B 1).1 (B 1).2
  let a13 := a11.times a12
  let a14 := IntWord.aff b 5 (B 3).1 (B 3).2
  let a15 := a13.times a14
  let a16 := a9.times (IntWord.const 0xc350)
  let a17 := a16.bump b 75
  let a18 := a17.bump b 5
  let a19 := a15.bump b 1
  let a20 := a18.plus a19
  let a21 := a7.times a1
  let a22 := IntWord.const 17
  let a23 := a22.times (IntWord.const 0x2710)
  let a24 := a23.bump b 75
  let a25 := a24.plus a12
  let a26 := a21.times a25
  let a27 := a26.times a14
  let a28 := a20.times (IntWord.const 0x30d40)
  let a29 := a28.bump b 15
  let a30 := a27.bump b 1
  let a31 := a29.plus a30
  let a32 := IntWord.const 9
  let a33 := a2.bump b 1
  let a34 := a33.minus a8
  let a35 := a32.times a34
  let a36 := IntWord.aff b 150 (B 0).1 (B 0).2
  let a37 := a36.times a34
  let a38 := a35.times a37
  let a39 := a38.times a37
  let a40 := a31.times (IntWord.const 1000)
  let a41 := a40.bump b 150
  let a42 := a41.bump b 150
  let a43 := a42.bump b 1
  let a44 := a43.bump b 1
  let a45 := a39.bump b 75
  let a46 := a45.bump b 15
  let a47 := a46.bump b 15
  let a48 := a47.bump b 5
  let a49 := a44.plus a48
  let a50 := IntWord.const 477
  let a51 := a50.times (IntWord.const 0x2710)
  let a52 := a51.bump b 15
  let a53 := a7.plus a52
  let a54 := IntWord.const 321
  let a55 := IntWord.const 1
  let a56 := a55.times (IntWord.const 0xc350)
  let a57 := a56.bump b 1
  let a58 := a8.minus a57
  let a59 := a54.times a58
  let a60 := a53.times (IntWord.const 5)
  let a61 := a60.bump b 1
  let a62 := a59.times (IntWord.const 2)
  let a63 := a62.bump b 15
  let a64 := a61.plus a63
  let a65 := IntWord.const 363
  let a66 := a58.times a58
  let a67 := a66.times a58
  let a68 := a65.times a67
  let a69 := a64.times (IntWord.const 0x1dcd6500)
  let a70 := a69.bump b 1
  let a71 := a70.bump b 1
  let a72 := a68.bump b 15
  let a73 := a71.plus a72
  let a74 := a37.times a73
  let a75 := a49.times (IntWord.const 25)
  let a76 := a75.bump b 1
  let a77 := a74.bump b 150
  let a78 := a77.bump b 75
  let a79 := a78.bump b 15
  let a80 := a79.bump b 5
  let a81 := a76.minus a80
  let a82 := a5.times a81
  let a83 := IntWord.const 17
  let a84 := a83.times a4
  let a85 := a84.times a1
  let a86 := a85.times a1
  let a87 := a14.times a14
  let a88 := a14.times (IntWord.const 0x186a0)
  let a89 := a88.bump b 5
  let a90 := a87.minus a89
  let a91 := a86.times a90
  let a92 := a82.bump b 5
  let a93 := a91.times (IntWord.const 0x2e90edd00)
  let a94 := a93.bump b 150
  let a95 := a94.bump b 150
  let a96 := a95.bump b 75
  let a97 := a96.bump b 15
  let a98 := a97.bump b 1
  let a99 := a98.bump b 1
  let a100 := a99.bump b 1
  let a101 := a100.bump b 1
  let a102 := a92.plus a101
  let a103 := a1.times a14
  let a104 := a4.times (IntWord.const 0x186a0)
  let a105 := a104.bump b 5
  let a106 := a105.minus a103
  let a107 := a106.times a106
  let a108 := a37.times a107
  let a109 := a108.times (IntWord.const 0x2625a0)
  let a110 := a109.bump b 150
  let a111 := a110.bump b 75
  let a112 := a111.bump b 15
  let a113 := a112.bump b 15
  let a114 := a113.bump b 1
  let a115 := a114.bump b 1
  let a116 := a115.bump b 1
  let a117 := a102.minus a116
  IntWord.pass b 450 a117
lemma berry10_ok : Proves 5 0x186a0 berry10 (fun u => 0 ≤ (1-u 2)*(1-u 2)*(0.79*u 2*u 4+0.94*u 2*u 1*u 3+0.79*u 2*u 2*(1.7+u 1)*u 3+9*(1-u 4)*(u 0*(1-u 4))*(u 0*(1-u 4))-u 0*(1-u 4)*(0.79*u 2+0.477+1.284*(u 4-0.5)+14.52*((u 4-0.5)*(u 4-0.5)*(u 4-0.5))))+0.85*(1-u 2)*u 2*u 2*(u 3*u 3-u 3)-u 0*(1-u 4)*((1-u 2-u 2*u 3)*(1-u 2-u 2*u 3))) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![150,75,15,5,1]
  let b := 166
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := hr 2
  have p2 := p0.scale 0x186a0
  have p3 := p2.lift 2
  have p4 := p3.sub p1 (by decide +kernel)
  have p5 := p4.mul p4
  have p6 := QR.atom (x:=t) (s:=s) (b:=b) 79 100 0.79 (by norm_num)
  have p7 := p6.mul p1
  have p8 := hr 4
  have p9 := p7.mul p8
  have p10 := QR.atom (x:=t) (s:=s) (b:=b) 47 50 0.94 (by norm_num)
  have p11 := p10.mul p1
  have p12 := hr 1
  have p13 := p11.mul p12
  have p14 := hr 3
  have p15 := p13.mul p14
  have p16 := p9.scale 0xc350
  have p17 := p16.lift 1
  have p18 := p17.lift 3
  have p19 := p15.lift 4
  have p20 := p18.add p19 (by decide +kernel)
  have p21 := p7.mul p1
  have p22 := QR.atom (x:=t) (s:=s) (b:=b) 17 10 1.7 (by norm_num)
  have p23 := p22.scale 0x2710
  have p24 := p23.lift 1
  have p25 := p24.add p12 (by decide +kernel)
  have p26 := p21.mul p25
  have p27 := p26.mul p14
  have p28 := p20.scale 0x30d40
  have p29 := p28.lift 2
  have p30 := p27.lift 4
  have p31 := p29.add p30 (by decide +kernel)
  have p32 := QR.atom (x:=t) (s:=s) (b:=b) 9 1 9 (by norm_num)
  have p33 := p2.lift 4
  have p34 := p33.sub p8 (by decide +kernel)
  have p35 := p32.mul p34
  have p36 := hr 0
  have p37 := p36.mul p34
  have p38 := p35.mul p37
  have p39 := p38.mul p37
  have p40 := p31.scale 1000
  have p41 := p40.lift 0
  have p42 := p41.lift 0
  have p43 := p42.lift 4
  have p44 := p43.lift 4
  have p45 := p39.lift 1
  have p46 := p45.lift 2
  have p47 := p46.lift 2
  have p48 := p47.lift 3
  have p49 := p44.add p48 (by decide +kernel)
  have p50 := QR.atom (x:=t) (s:=s) (b:=b) 477 1000 0.477 (by norm_num)
  have p51 := p50.scale 0x2710
  have p52 := p51.lift 2
  have p53 := p7.add p52 (by decide +kernel)
  have p54 := QR.atom (x:=t) (s:=s) (b:=b) 321 250 1.284 (by norm_num)
  have p55 := QR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p56 := p55.scale 0xc350
  have p57 := p56.lift 4
  have p58 := p8.sub p57 (by decide +kernel)
  have p59 := p54.mul p58
  have p60 := p53.scale 5
  have p61 := p60.lift 4
  have p62 := p59.scale 2
  have p63 := p62.lift 2
  have p64 := p61.add p63 (by decide +kernel)
  have p65 := QR.atom (x:=t) (s:=s) (b:=b) 363 25 14.52 (by norm_num)
  have p66 := p58.mul p58
  have p67 := p66.mul p58
  have p68 := p65.mul p67
  have p69 := p64.scale 0x1dcd6500
  have p70 := p69.lift 4
  have p71 := p70.lift 4
  have p72 := p68.lift 2
  have p73 := p71.add p72 (by decide +kernel)
  have p74 := p37.mul p73
  have p75 := p49.scale 25
  have p76 := p75.lift 4
  have p77 := p74.lift 0
  have p78 := p77.lift 1
  have p79 := p78.lift 2
  have p80 := p79.lift 3
  have p81 := p76.sub p80 (by decide +kernel)
  have p82 := p5.mul p81
  have p83 := QR.atom (x:=t) (s:=s) (b:=b) 17 20 0.85 (by norm_num)
  have p84 := p83.mul p4
  have p85 := p84.mul p1
  have p86 := p85.mul p1
  have p87 := p14.mul p14
  have p88 := p14.scale 0x186a0
  have p89 := p88.lift 3
  have p90 := p87.sub p89 (by decide +kernel)
  have p91 := p86.mul p90
  have p92 := p82.lift 3
  have p93 := p91.scale 0x2e90edd00
  have p94 := p93.lift 0
  have p95 := p94.lift 0
  have p96 := p95.lift 1
  have p97 := p96.lift 2
  have p98 := p97.lift 4
  have p99 := p98.lift 4
  have p100 := p99.lift 4
  have p101 := p100.lift 4
  have p102 := p92.add p101 (by decide +kernel)
  have p103 := p1.mul p14
  have p104 := p4.scale 0x186a0
  have p105 := p104.lift 3
  have p106 := p105.sub p103 (by decide +kernel)
  have p107 := p106.mul p106
  have p108 := p37.mul p107
  have p109 := p108.scale 0x2625a0
  have p110 := p109.lift 0
  have p111 := p110.lift 1
  have p112 := p111.lift 2
  have p113 := p112.lift 2
  have p114 := p113.lift 4
  have p115 := p114.lift 4
  have p116 := p115.lift 4
  have p117 := p102.sub p116 (by decide +kernel)
  refine p117.yes (m:=450) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=150) rfl ?_
  refine Grid.next (n:=75) rfl ?_
  refine Grid.next (n:=15) rfl ?_
  refine Grid.next (n:=5) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _
def berry11 (B : Block 5) : Bool :=
  let b := 89
  let a0 := IntWord.const 1
  let a1 := IntWord.aff b 4 (B 2).1 (B 2).2
  let a2 := a0.times (IntWord.const 0x186a0)
  let a3 := a2.bump b 4
  let a4 := a3.minus a1
  let a5 := IntWord.aff b 1 (B 4).1 (B 4).2
  let a6 := IntWord.aff b 2 (B 3).1 (B 3).2
  let a7 := a2.bump b 2
  let a8 := a7.plus a6
  let a9 := a1.times a8
  let a10 := a5.times (IntWord.const 0x186a0)
  let a11 := a10.bump b 4
  let a12 := a11.bump b 2
  let a13 := a9.bump b 1
  let a14 := a12.minus a13
  let a15 := a4.times a14
  let a16 := IntWord.aff b 12 (B 1).1 (B 1).2
  let a17 := a1.times a16
  let a18 := a15.bump b 12
  let a19 := a17.times (IntWord.const 0x186a0)
  let a20 := a19.bump b 4
  let a21 := a20.bump b 2
  let a22 := a21.bump b 1
  let a23 := a18.minus a22
  let a24 := IntWord.const 2
  let a25 := a24.times a1
  let a26 := a3.minus a25
  let a27 := a1.times a26
  let a28 := a27.times a16
  let a29 := a28.times a8
  let a30 := a23.times (IntWord.const 0x186a0)
  let a31 := a29.bump b 1
  let a32 := a30.minus a31
  IntWord.pass b 24 a32
lemma berry11_ok : Proves 5 0x186a0 berry11 (fun u => 0 ≤ (1-u 2)*(u 4-u 2*(1+u 3))-u 2*u 1-u 2*(1-2*u 2)*u 1*(1+u 3)) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![24,12,4,2,1]
  let b := 89
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := hr 2
  have p2 := p0.scale 0x186a0
  have p3 := p2.lift 2
  have p4 := p3.sub p1 (by decide +kernel)
  have p5 := hr 4
  have p6 := hr 3
  have p7 := p2.lift 3
  have p8 := p7.add p6 (by decide +kernel)
  have p9 := p1.mul p8
  have p10 := p5.scale 0x186a0
  have p11 := p10.lift 2
  have p12 := p11.lift 3
  have p13 := p9.lift 4
  have p14 := p12.sub p13 (by decide +kernel)
  have p15 := p4.mul p14
  have p16 := hr 1
  have p17 := p1.mul p16
  have p18 := p15.lift 1
  have p19 := p17.scale 0x186a0
  have p20 := p19.lift 2
  have p21 := p20.lift 3
  have p22 := p21.lift 4
  have p23 := p18.sub p22 (by decide +kernel)
  have p24 := QR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p25 := p24.mul p1
  have p26 := p3.sub p25 (by decide +kernel)
  have p27 := p1.mul p26
  have p28 := p27.mul p16
  have p29 := p28.mul p8
  have p30 := p23.scale 0x186a0
  have p31 := p29.lift 4
  have p32 := p30.sub p31 (by decide +kernel)
  refine p32.yes (m:=24) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=24) rfl ?_
  refine Grid.next (n:=12) rfl ?_
  refine Grid.next (n:=4) rfl ?_
  refine Grid.next (n:=2) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _
def berry12 (B : Block 5) : Bool :=
  let b := 235
  let a0 := IntWord.const 1
  let a1 := IntWord.const 2
  let a2 := IntWord.aff b 20 (B 2).1 (B 2).2
  let a3 := a1.times a2
  let a4 := a0.times (IntWord.const 0x186a0)
  let a5 := a4.bump b 20
  let a6 := a5.minus a3
  let a7 := a5.minus a2
  let a8 := a6.times a7
  let a9 := IntWord.const 67
  let a10 := IntWord.const 19
  let a11 := IntWord.aff b 140 (B 1).1 (B 1).2
  let a12 := a10.times a11
  let a13 := a9.times (IntWord.const 0x3e80)
  let a14 := a13.bump b 140
  let a15 := a14.minus a12
  let a16 := a2.times a15
  let a17 := IntWord.aff b 5 (B 3).1 (B 3).2
  let a18 := a16.times a17
  let a19 := a8.times (IntWord.const 0x1e8480)
  let a20 := a19.bump b 140
  let a21 := a20.bump b 5
  let a22 := a18.bump b 20
  let a23 := a21.plus a22
  let a24 := a7.times a7
  let a25 := IntWord.const 79
  let a26 := a25.times a2
  let a27 := IntWord.aff b 1 (B 4).1 (B 4).2
  let a28 := a26.times a27
  let a29 := IntWord.const 47
  let a30 := a29.times a2
  let a31 := a30.times a11
  let a32 := a31.times a17
  let a33 := a28.times (IntWord.const 0xc350)
  let a34 := a33.bump b 140
  let a35 := a34.bump b 5
  let a36 := a32.bump b 1
  let a37 := a35.plus a36
  let a38 := a26.times a2
  let a39 := IntWord.const 17
  let a40 := a39.times (IntWord.const 0x2710)
  let a41 := a40.bump b 140
  let a42 := a41.plus a11
  let a43 := a38.times a42
  let a44 := a43.times a17
  let a45 := a37.times (IntWord.const 0x30d40)
  let a46 := a45.bump b 20
  let a47 := a44.bump b 1
  let a48 := a46.plus a47
  let a49 := IntWord.const 9
  let a50 := a4.bump b 1
  let a51 := a50.minus a27
  let a52 := a49.times a51
  let a53 := IntWord.aff b 420 (B 0).1 (B 0).2
  let a54 := a53.times a51
  let a55 := a52.times a54
  let a56 := a55.times a54
  let a57 := a48.times (IntWord.const 1000)
  let a58 := a57.bump b 420
  let a59 := a58.bump b 420
  let a60 := a59.bump b 1
  let a61 := a60.bump b 1
  let a62 := a56.bump b 140
  let a63 := a62.bump b 20
  let a64 := a63.bump b 20
  let a65 := a64.bump b 5
  let a66 := a61.plus a65
  let a67 := IntWord.const 477
  let a68 := a67.times (IntWord.const 0x2710)
  let a69 := a68.bump b 20
  let a70 := a26.plus a69
  let a71 := IntWord.const 321
  let a72 := IntWord.const 1
  let a73 := a72.times (IntWord.const 0xc350)
  let a74 := a73.bump b 1
  let a75 := a27.minus a74
  let a76 := a71.times a75
  let a77 := a70.times (IntWord.const 5)
  let a78 := a77.bump b 1
  let a79 := a76.times (IntWord.const 2)
  let a80 := a79.bump b 20
  let a81 := a78.plus a80
  let a82 := IntWord.const 363
  let a83 := a75.times a75
  let a84 := a83.times a75
  let a85 := a82.times a84
  let a86 := a81.times (IntWord.const 0x1dcd6500)
  let a87 := a86.bump b 1
  let a88 := a87.bump b 1
  let a89 := a85.bump b 20
  let a90 := a88.plus a89
  let a91 := a54.times a90
  let a92 := a66.times (IntWord.const 25)
  let a93 := a92.bump b 1
  let a94 := a91.bump b 420
  let a95 := a94.bump b 140
  let a96 := a95.bump b 20
  let a97 := a96.bump b 5
  let a98 := a93.minus a97
  let a99 := a24.times a98
  let a100 := IntWord.const 17
  let a101 := a100.times a7
  let a102 := a101.times a2
  let a103 := a102.times a2
  let a104 := a17.times a17
  let a105 := a17.times (IntWord.const 0x186a0)
  let a106 := a105.bump b 5
  let a107 := a104.minus a106
  let a108 := a103.times a107
  let a109 := a99.bump b 5
  let a110 := a108.times (IntWord.const 0x2e90edd00)
  let a111 := a110.bump b 420
  let a112 := a111.bump b 420
  let a113 := a112.bump b 140
  let a114 := a113.bump b 20
  let a115 := a114.bump b 1
  let a116 := a115.bump b 1
  let a117 := a116.bump b 1
  let a118 := a117.bump b 1
  let a119 := a109.plus a118
  let a120 := a2.times a17
  let a121 := a7.times (IntWord.const 0x186a0)
  let a122 := a121.bump b 5
  let a123 := a122.minus a120
  let a124 := a123.times a123
  let a125 := a54.times a124
  let a126 := a125.times (IntWord.const 0x2625a0)
  let a127 := a126.bump b 420
  let a128 := a127.bump b 140
  let a129 := a128.bump b 20
  let a130 := a129.bump b 20
  let a131 := a130.bump b 1
  let a132 := a131.bump b 1
  let a133 := a132.bump b 1
  let a134 := a119.minus a133
  let a135 := a23.times a134
  let a136 := a10.times a6
  let a137 := a4.bump b 5
  let a138 := a137.plus a17
  let a139 := a2.times a138
  let a140 := a27.times (IntWord.const 0x186a0)
  let a141 := a140.bump b 20
  let a142 := a141.bump b 5
  let a143 := a139.bump b 1
  let a144 := a142.minus a143
  let a145 := a7.times a144
  let a146 := a2.times a11
  let a147 := a145.bump b 140
  let a148 := a146.times (IntWord.const 0x186a0)
  let a149 := a148.bump b 20
  let a150 := a149.bump b 5
  let a151 := a150.bump b 1
  let a152 := a147.minus a151
  let a153 := a2.times a6
  let a154 := a153.times a11
  let a155 := a154.times a138
  let a156 := a152.times (IntWord.const 0x186a0)
  let a157 := a155.bump b 1
  let a158 := a156.minus a157
  let a159 := a136.times a158
  let a160 := a159.times a158
  let a161 := a160.times (IntWord.const 0x2625a0)
  let a162 := a161.bump b 420
  let a163 := a162.bump b 420
  let a164 := a163.bump b 20
  let a165 := a164.bump b 5
  let a166 := a165.bump b 1
  let a167 := a166.bump b 1
  let a168 := a135.plus a167
  IntWord.pass b 0x4ec a168
lemma berry12_ok : Proves 5 0x186a0 berry12 (fun u => 0 ≤ ((1-2*u 2)*(1-u 2)+u 2*(0.536-0.95*u 1)*u 3)*((1-u 2)*(1-u 2)*(0.79*u 2*u 4+0.94*u 2*u 1*u 3+0.79*u 2*u 2*(1.7+u 1)*u 3+9*(1-u 4)*(u 0*(1-u 4))*(u 0*(1-u 4))-u 0*(1-u 4)*(0.79*u 2+0.477+1.284*(u 4-0.5)+14.52*((u 4-0.5)*(u 4-0.5)*(u 4-0.5))))+0.85*(1-u 2)*u 2*u 2*(u 3*u 3-u 3)-u 0*(1-u 4)*((1-u 2-u 2*u 3)*(1-u 2-u 2*u 3)))+0.95*(1-2*u 2)*((1-u 2)*(u 4-u 2*(1+u 3))-u 2*u 1-u 2*(1-2*u 2)*u 1*(1+u 3))*((1-u 2)*(u 4-u 2*(1+u 3))-u 2*u 1-u 2*(1-2*u 2)*u 1*(1+u 3))) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![420,140,20,5,1]
  let b := 235
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := QR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p2 := hr 2
  have p3 := p1.mul p2
  have p4 := p0.scale 0x186a0
  have p5 := p4.lift 2
  have p6 := p5.sub p3 (by decide +kernel)
  have p7 := p5.sub p2 (by decide +kernel)
  have p8 := p6.mul p7
  have p9 := QR.atom (x:=t) (s:=s) (b:=b) 67 125 0.536 (by norm_num)
  have p10 := QR.atom (x:=t) (s:=s) (b:=b) 19 20 0.95 (by norm_num)
  have p11 := hr 1
  have p12 := p10.mul p11
  have p13 := p9.scale 0x3e80
  have p14 := p13.lift 1
  have p15 := p14.sub p12 (by decide +kernel)
  have p16 := p2.mul p15
  have p17 := hr 3
  have p18 := p16.mul p17
  have p19 := p8.scale 0x1e8480
  have p20 := p19.lift 1
  have p21 := p20.lift 3
  have p22 := p18.lift 2
  have p23 := p21.add p22 (by decide +kernel)
  have p24 := p7.mul p7
  have p25 := QR.atom (x:=t) (s:=s) (b:=b) 79 100 0.79 (by norm_num)
  have p26 := p25.mul p2
  have p27 := hr 4
  have p28 := p26.mul p27
  have p29 := QR.atom (x:=t) (s:=s) (b:=b) 47 50 0.94 (by norm_num)
  have p30 := p29.mul p2
  have p31 := p30.mul p11
  have p32 := p31.mul p17
  have p33 := p28.scale 0xc350
  have p34 := p33.lift 1
  have p35 := p34.lift 3
  have p36 := p32.lift 4
  have p37 := p35.add p36 (by decide +kernel)
  have p38 := p26.mul p2
  have p39 := QR.atom (x:=t) (s:=s) (b:=b) 17 10 1.7 (by norm_num)
  have p40 := p39.scale 0x2710
  have p41 := p40.lift 1
  have p42 := p41.add p11 (by decide +kernel)
  have p43 := p38.mul p42
  have p44 := p43.mul p17
  have p45 := p37.scale 0x30d40
  have p46 := p45.lift 2
  have p47 := p44.lift 4
  have p48 := p46.add p47 (by decide +kernel)
  have p49 := QR.atom (x:=t) (s:=s) (b:=b) 9 1 9 (by norm_num)
  have p50 := p4.lift 4
  have p51 := p50.sub p27 (by decide +kernel)
  have p52 := p49.mul p51
  have p53 := hr 0
  have p54 := p53.mul p51
  have p55 := p52.mul p54
  have p56 := p55.mul p54
  have p57 := p48.scale 1000
  have p58 := p57.lift 0
  have p59 := p58.lift 0
  have p60 := p59.lift 4
  have p61 := p60.lift 4
  have p62 := p56.lift 1
  have p63 := p62.lift 2
  have p64 := p63.lift 2
  have p65 := p64.lift 3
  have p66 := p61.add p65 (by decide +kernel)
  have p67 := QR.atom (x:=t) (s:=s) (b:=b) 477 1000 0.477 (by norm_num)
  have p68 := p67.scale 0x2710
  have p69 := p68.lift 2
  have p70 := p26.add p69 (by decide +kernel)
  have p71 := QR.atom (x:=t) (s:=s) (b:=b) 321 250 1.284 (by norm_num)
  have p72 := QR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p73 := p72.scale 0xc350
  have p74 := p73.lift 4
  have p75 := p27.sub p74 (by decide +kernel)
  have p76 := p71.mul p75
  have p77 := p70.scale 5
  have p78 := p77.lift 4
  have p79 := p76.scale 2
  have p80 := p79.lift 2
  have p81 := p78.add p80 (by decide +kernel)
  have p82 := QR.atom (x:=t) (s:=s) (b:=b) 363 25 14.52 (by norm_num)
  have p83 := p75.mul p75
  have p84 := p83.mul p75
  have p85 := p82.mul p84
  have p86 := p81.scale 0x1dcd6500
  have p87 := p86.lift 4
  have p88 := p87.lift 4
  have p89 := p85.lift 2
  have p90 := p88.add p89 (by decide +kernel)
  have p91 := p54.mul p90
  have p92 := p66.scale 25
  have p93 := p92.lift 4
  have p94 := p91.lift 0
  have p95 := p94.lift 1
  have p96 := p95.lift 2
  have p97 := p96.lift 3
  have p98 := p93.sub p97 (by decide +kernel)
  have p99 := p24.mul p98
  have p100 := QR.atom (x:=t) (s:=s) (b:=b) 17 20 0.85 (by norm_num)
  have p101 := p100.mul p7
  have p102 := p101.mul p2
  have p103 := p102.mul p2
  have p104 := p17.mul p17
  have p105 := p17.scale 0x186a0
  have p106 := p105.lift 3
  have p107 := p104.sub p106 (by decide +kernel)
  have p108 := p103.mul p107
  have p109 := p99.lift 3
  have p110 := p108.scale 0x2e90edd00
  have p111 := p110.lift 0
  have p112 := p111.lift 0
  have p113 := p112.lift 1
  have p114 := p113.lift 2
  have p115 := p114.lift 4
  have p116 := p115.lift 4
  have p117 := p116.lift 4
  have p118 := p117.lift 4
  have p119 := p109.add p118 (by decide +kernel)
  have p120 := p2.mul p17
  have p121 := p7.scale 0x186a0
  have p122 := p121.lift 3
  have p123 := p122.sub p120 (by decide +kernel)
  have p124 := p123.mul p123
  have p125 := p54.mul p124
  have p126 := p125.scale 0x2625a0
  have p127 := p126.lift 0
  have p128 := p127.lift 1
  have p129 := p128.lift 2
  have p130 := p129.lift 2
  have p131 := p130.lift 4
  have p132 := p131.lift 4
  have p133 := p132.lift 4
  have p134 := p119.sub p133 (by decide +kernel)
  have p135 := p23.mul p134
  have p136 := p10.mul p6
  have p137 := p4.lift 3
  have p138 := p137.add p17 (by decide +kernel)
  have p139 := p2.mul p138
  have p140 := p27.scale 0x186a0
  have p141 := p140.lift 2
  have p142 := p141.lift 3
  have p143 := p139.lift 4
  have p144 := p142.sub p143 (by decide +kernel)
  have p145 := p7.mul p144
  have p146 := p2.mul p11
  have p147 := p145.lift 1
  have p148 := p146.scale 0x186a0
  have p149 := p148.lift 2
  have p150 := p149.lift 3
  have p151 := p150.lift 4
  have p152 := p147.sub p151 (by decide +kernel)
  have p153 := p2.mul p6
  have p154 := p153.mul p11
  have p155 := p154.mul p138
  have p156 := p152.scale 0x186a0
  have p157 := p155.lift 4
  have p158 := p156.sub p157 (by decide +kernel)
  have p159 := p136.mul p158
  have p160 := p159.mul p158
  have p161 := p160.scale 0x2625a0
  have p162 := p161.lift 0
  have p163 := p162.lift 0
  have p164 := p163.lift 2
  have p165 := p164.lift 3
  have p166 := p165.lift 4
  have p167 := p166.lift 4
  have p168 := p135.add p167 (by decide +kernel)
  refine p168.yes (m:=0x4ec) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=420) rfl ?_
  refine Grid.next (n:=140) rfl ?_
  refine Grid.next (n:=20) rfl ?_
  refine Grid.next (n:=5) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _
def check1 (B : Block 5) (n : ℕ) :=
  if n=0 then berry10 B else berry11 B && berry12 B
lemma sound1 (u : Fin 5 → ℝ) (B : Block 5) (n : ℕ) (h : Inside 0x186a0 B u)
    (ok : check1 B n = true) : yes field1 (u 2) (u 1) (u 3) (u 4) (u 0*(1-u 4)) := by
  unfold check1 at ok
  split at ok
  · exact Or.inl (berry10_ok u B h ok)
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
  exact Or.inr ⟨berry11_ok u B h a,berry12_ok u B h b⟩
def tree10 : Tree 5 :=
  (Bits.readTree 16 0x4210800028030d40801b0061a80803380927c2c2108000280186a0c20000a0061a830840001400927c60000a00753050000500186a100980030d4100c9007a125842108000280124f8c0001400ea60a0000a0030d42013000dbbaa019200f424a01f40061a8202560027f6605040124f8a05c800c3502062a0186a0308420000a003d083080002800f420801b002ab9ac00014019a28a0000a00afc850000500157b3012b00249f180002801d4c14000140061a86108000280061a8c20000a007a12a006c007530401300030d42019200927cb08000280124f8c0001400ea60a0000a0030d43084000140030d460000a007530400ce0030d42013000927ca02b80027f6608760061a83000c35180061a8800e8009fd9c0001400ea608025c0061a84000200493ea01e00061a82000100186a501490030d4505e10061a81060d00c350106390061a8509ab00c3505)
lemma checked10 : tree10.run check1 ![(0,0x186a0),(0,0x7530),(0x10fb,0x16fb),(0,0),(0,0x186a0)] = true := by decide +kernel
def tree11 : Tree 5 :=
  (.fork 4 0xc350
    (.fork 3 0x9eb10
      (.fork 4 0x61a8
        (.fork 0 0xc350
          (.fork 0 0x61a8
            (.fork 3 0x5b8d8
              (.fork 4 0x30d4
                (.fork 3 0x39fbc
                  (.fork 4 0x186a (.leaf 0) (.fork 0 0x30d4 (.fork 0 0x186a (.leaf 0) (.leaf 0)) (.leaf 0)))
                  (.leaf 0))
                (.fork 3 0x39fbc
                  (.fork 2 0x13fb
                    (.fork 4 0x493e
                      (.fork 0 0x30d4
                        (.fork 1 0x3a98
                          (.fork 3 0x2932e
                            (.fork 2 0x127b
                              (.fork 4 0x3d09
                                (.fork 0 0x186a (.fork 0 0xc35 (.leaf 0) (.leaf 0)) (.leaf 0))
                                (.fork 0 0x186a (.leaf 1) (.leaf 1)))
                              (.fork 4 0x3d09
                                (.fork 0 0x186a (.fork 0 0xc35 (.leaf 0) (.leaf 0)) (.leaf 0))
                                (.fork 0 0x186a
                                  (.fork 1 0x1d4c (.leaf 1) (.fork 3 0x20ce7 (.leaf 1) (.leaf 0)))
                                  (.fork 1 0x1d4c (.leaf 1) (.leaf 0)))))
                            (.fork 0 0x186a (.fork 0 0xc35 (.leaf 0) (.leaf 0)) (.leaf 0)))
                          (.fork 0 0x186a (.leaf 0) (.leaf 0)))
                        (.leaf 0))
                      (.fork 0 0x30d4
                        (.fork 1 0x3a98
                          (.fork 3 0x2932e
                            (.fork 0 0x186a (.leaf 1) (.leaf 1))
                            (.fork 2 0x127b
                              (.fork 4 0x5573
                                (.fork 0 0x186a (.fork 1 0x1d4c (.leaf 1) (.leaf 0)) (.fork 1 0x1d4c (.leaf 1) (.leaf 0)))
                                (.fork 0 0x186a (.leaf 1) (.leaf 1)))
                              (.fork 4 0x5573
                                (.fork 0 0x186a
                                  (.fork 3 0x31975 (.leaf 1) (.leaf 0))
                                  (.fork 3 0x31975 (.leaf 1) (.leaf 0)))
                                (.fork 0 0x186a (.leaf 1) (.leaf 1)))))
                          (.fork 3 0x2932e
                            (.fork 2 0x127b
                              (.fork 0 0x186a (.leaf 1) (.leaf 1))
                              (.fork 4 0x5573
                                (.fork 0 0x186a
                                  (.fork 1 0x57e4 (.leaf 1) (.leaf 0))
                                  (.fork 1 0x57e4 (.leaf 1) (.leaf 0)))
                                (.fork 0 0x186a (.leaf 1) (.leaf 1))))
                            (.fork 0 0x186a
                              (.leaf 0)
                              (.fork 2 0x127b
                                (.fork 4 0x5573 (.leaf 0) (.fork 1 0x57e4 (.leaf 1) (.leaf 0)))
                                (.leaf 0)))))
                        (.fork 4 0x5573
                          (.leaf 0)
                          (.fork 1 0x3a98 (.leaf 1) (.fork 3 0x2932e (.leaf 1) (.leaf 0))))))
                    (.fork 4 0x493e
                      (.fork 0 0x30d4
                        (.fork 0 0x186a
                          (.fork 1 0x3a98
                            (.fork 3 0x2932e
                              (.fork 1 0x1d4c
                                (.fork 0 0xc35
                                  (.leaf 0)
                                  (.fork 2 0x157b
                                    (.fork 4 0x3d09 (.leaf 0) (.fork 3 0x20ce7 (.leaf 1) (.leaf 0)))
                                    (.leaf 0)))
                                (.leaf 0))
                              (.leaf 0))
                            (.leaf 0))
                          (.leaf 0))
                        (.leaf 0))
                      (.fork 0 0x30d4
                        (.fork 1 0x3a98
                          (.fork 3 0x2932e
                            (.fork 2 0x157b
                              (.fork 0 0x186a (.leaf 1) (.leaf 1))
                              (.fork 4 0x5573
                                (.fork 0 0x186a
                                  (.fork 1 0x1d4c (.leaf 1) (.fork 3 0x20ce7 (.leaf 1) (.leaf 0)))
                                  (.fork 1 0x1d4c (.leaf 1) (.fork 3 0x20ce7 (.leaf 1) (.leaf 0))))
                                (.fork 0 0x186a (.leaf 1) (.leaf 1))))
                            (.fork 2 0x157b
                              (.fork 4 0x5573
                                (.fork 0 0x186a (.leaf 0) (.leaf 0))
                                (.fork 0 0x186a
                                  (.fork 1 0x1d4c (.leaf 1) (.leaf 0))
                                  (.fork 1 0x1d4c (.leaf 1) (.fork 3 0x31975 (.leaf 1) (.leaf 0)))))
                              (.fork 4 0x5573
                                (.fork 0 0x186a (.leaf 0) (.leaf 0))
                                (.fork 0 0x186a (.fork 1 0x1d4c (.leaf 1) (.leaf 0)) (.fork 1 0x1d4c (.leaf 1) (.leaf 0))))))
                          (.fork 3 0x2932e
                            (.fork 2 0x157b
                              (.fork 4 0x5573 (.fork 0 0x186a (.leaf 0) (.leaf 0)) (.fork 0 0x186a (.leaf 1) (.leaf 1)))
                              (.fork 4 0x5573
                                (.fork 0 0x186a (.leaf 0) (.leaf 0))
                                (.fork 0 0x186a
                                  (.fork 1 0x57e4 (.leaf 1) (.leaf 0))
                                  (.fork 3 0x20ce7 (.leaf 1) (.leaf 0)))))
                            (.fork 0 0x186a (.leaf 0) (.leaf 0))))
                        (.fork 3 0x2932e
                          (.fork 4 0x5573 (.leaf 0) (.fork 1 0x3a98 (.leaf 1) (.fork 2 0x157b (.leaf 1) (.leaf 0))))
                          (.leaf 0)))))
                  (.fork 0 0x30d4
                    (.fork 2 0x13fb
                      (.fork 4 0x493e
                        (.fork 0 0x186a (.leaf 0) (.leaf 0))
                        (.fork 1 0x3a98
                          (.fork 3 0x4ac4a
                            (.fork 2 0x127b
                              (.fork 4 0x5573
                                (.fork 0 0x186a (.leaf 0) (.leaf 0))
                                (.fork 0 0x186a (.fork 1 0x1d4c (.leaf 1) (.leaf 0)) (.fork 1 0x1d4c (.leaf 1) (.leaf 0))))
                              (.fork 0 0x186a (.leaf 0) (.leaf 0)))
                            (.fork 0 0x186a (.leaf 0) (.leaf 0)))
                          (.fork 0 0x186a (.leaf 0) (.leaf 0))))
                      (.fork 0 0x186a (.leaf 0) (.leaf 0)))
                    (.leaf 0))))
              (.fork 0 0x30d4 (.leaf 0) (.leaf 0)))
            (.leaf 0))
          (.leaf 0))
        (.fork 0 0xc350
          (.fork 3 0x5b8d8
            (.fork 4 0x927c
              (.fork 0 0x61a8
                (.fork 3 0x39fbc
                  (.fork 2 0x13fb
                    (.fork 0 0x30d4 (.fork 0 0x186a (.leaf 1) (.leaf 1)) (.leaf 1))
                    (.fork 4 0x7a12
                      (.fork 0 0x30d4
                        (.fork 1 0x3a98
                          (.fork 0 0x186a (.leaf 1) (.leaf 1))
                          (.fork 4 0x6ddd
                            (.fork 3 0x2932e
                              (.fork 0 0x186a (.leaf 1) (.leaf 1))
                              (.fork 0 0x186a (.leaf 0) (.fork 3 0x31975 (.leaf 1) (.leaf 0))))
                            (.leaf 1)))
                        (.fork 1 0x3a98
                          (.leaf 1)
                          (.fork 3 0x2932e (.leaf 1) (.fork 4 0x6ddd (.leaf 0) (.leaf 1)))))
                      (.fork 0 0x30d4 (.leaf 1) (.leaf 1))))
                  (.fork 2 0x13fb
                    (.fork 4 0x7a12
                      (.fork 0 0x30d4
                        (.fork 1 0x3a98
                          (.fork 3 0x4ac4a
                            (.fork 0 0x186a (.leaf 1) (.leaf 1))
                            (.fork 0 0x186a
                              (.leaf 0)
                              (.fork 1 0x1d4c (.fork 2 0x127b (.leaf 1) (.fork 4 0x6ddd (.leaf 0) (.leaf 1))) (.leaf 0))))
                          (.fork 3 0x4ac4a (.fork 2 0x127b (.fork 1 0x57e4 (.leaf 1) (.leaf 0)) (.leaf 0)) (.leaf 0)))
                        (.fork 1 0x3a98
                          (.fork 3 0x4ac4a (.leaf 1) (.fork 2 0x127b (.fork 4 0x6ddd (.leaf 0) (.leaf 1)) (.leaf 0)))
                          (.fork 3 0x4ac4a (.fork 2 0x127b (.fork 4 0x6ddd (.leaf 0) (.leaf 1)) (.leaf 0)) (.leaf 0))))
                      (.fork 0 0x30d4
                        (.fork 1 0x3a98 (.leaf 1) (.fork 3 0x4ac4a (.leaf 1) (.leaf 0)))
                        (.fork 1 0x3a98
                          (.leaf 1)
                          (.fork 3 0x4ac4a (.leaf 1) (.fork 2 0x127b (.leaf 1) (.leaf 0))))))
                    (.fork 4 0x7a12
                      (.fork 0 0x30d4
                        (.fork 1 0x3a98
                          (.fork 3 0x4ac4a
                            (.fork 2 0x157b
                              (.fork 4 0x6ddd (.fork 0 0x186a (.leaf 0) (.fork 1 0x1d4c (.leaf 1) (.leaf 0))) (.leaf 1))
                              (.fork 0 0x186a (.leaf 0) (.fork 4 0x6ddd (.leaf 0) (.fork 1 0x1d4c (.leaf 1) (.leaf 0)))))
                            (.leaf 0))
                          (.leaf 0))
                        (.fork 1 0x3a98
                          (.fork 3 0x4ac4a (.fork 4 0x6ddd (.leaf 0) (.fork 1 0x1d4c (.leaf 1) (.leaf 0))) (.leaf 0))
                          (.leaf 0)))
                      (.fork 0 0x30d4
                        (.fork 1 0x3a98
                          (.fork 3 0x4ac4a (.leaf 1) (.fork 2 0x157b (.leaf 1) (.leaf 0)))
                          (.fork 3 0x4ac4a (.fork 2 0x157b (.leaf 1) (.leaf 0)) (.leaf 0)))
                        (.fork 1 0x3a98
                          (.fork 3 0x4ac4a (.leaf 1) (.fork 4 0x8647 (.leaf 0) (.leaf 1)))
                          (.fork 3 0x4ac4a (.fork 4 0x8647 (.leaf 0) (.leaf 1)) (.leaf 0)))))))
                (.fork 4 0x7a12
                  (.leaf 0)
                  (.fork 3 0x39fbc
                    (.leaf 1)
                    (.fork 0 0x927c
                      (.fork 1 0x3a98 (.fork 3 0x4ac4a (.leaf 1) (.leaf 0)) (.leaf 0))
                      (.leaf 0)))))
              (.fork 0 0x61a8
                (.fork 4 0xaae6
                  (.fork 3 0x39fbc
                    (.fork 0 0x30d4 (.leaf 1) (.leaf 1))
                    (.fork 2 0x13fb
                      (.fork 0 0x30d4 (.leaf 1) (.leaf 1))
                      (.fork 0 0x30d4
                        (.fork 1 0x3a98 (.leaf 1) (.fork 3 0x4ac4a (.leaf 1) (.leaf 0)))
                        (.fork 1 0x3a98
                          (.leaf 1)
                          (.fork 3 0x4ac4a (.leaf 1) (.fork 2 0x157b (.leaf 1) (.leaf 0)))))))
                  (.leaf 1))
                (.fork 3 0x39fbc
                  (.leaf 1)
                  (.fork 2 0x13fb
                    (.leaf 1)
                    (.fork 4 0xaae6
                      (.fork 0 0x927c
                        (.fork 1 0x3a98 (.leaf 1) (.fork 3 0x4ac4a (.leaf 1) (.leaf 0)))
                        (.leaf 0))
                      (.leaf 1))))))
            (.fork 4 0x927c
              (.fork 0 0x61a8
                (.fork 3 0x7d1f4
                  (.fork 2 0x13fb
                    (.fork 4 0x7a12
                      (.fork 0 0x30d4 (.leaf 0) (.leaf 0))
                      (.fork 0 0x30d4
                        (.fork 1 0x3a98
                          (.fork 3 0x6c566 (.fork 2 0x127b (.leaf 1) (.leaf 0)) (.leaf 0))
                          (.leaf 0))
                        (.fork 1 0x3a98
                          (.fork 3 0x6c566 (.fork 4 0x8647 (.leaf 0) (.leaf 1)) (.leaf 0))
                          (.leaf 0))))
                    (.fork 0 0x30d4 (.leaf 0) (.leaf 0)))
                  (.fork 0 0x30d4 (.leaf 0) (.leaf 0)))
                (.leaf 0))
              (.fork 0 0x61a8
                (.fork 3 0x7d1f4
                  (.fork 2 0x13fb
                    (.fork 4 0xaae6
                      (.fork 0 0x30d4
                        (.fork 1 0x3a98 (.leaf 1) (.leaf 0))
                        (.fork 1 0x3a98 (.leaf 1) (.fork 3 0x6c566 (.leaf 1) (.leaf 0))))
                      (.leaf 1))
                    (.fork 0 0x30d4
                      (.leaf 0)
                      (.fork 1 0x3a98 (.fork 3 0x6c566 (.leaf 1) (.leaf 0)) (.leaf 0))))
                  (.fork 2 0x13fb
                    (.fork 0 0x30d4
                      (.leaf 0)
                      (.fork 4 0xaae6
                        (.leaf 0)
                        (.fork 1 0x3a98 (.fork 3 0x8de82 (.leaf 1) (.leaf 0)) (.leaf 0))))
                    (.leaf 0)))
                (.fork 3 0x7d1f4
                  (.fork 2 0x13fb
                    (.fork 4 0xaae6 (.fork 1 0x3a98 (.leaf 1) (.leaf 0)) (.leaf 1))
                    (.fork 4 0xaae6 (.leaf 0) (.fork 1 0x3a98 (.leaf 1) (.leaf 0))))
                  (.fork 2 0x13fb
                    (.fork 4 0xaae6
                      (.leaf 0)
                      (.fork 0 0x927c
                        (.fork 1 0x3a98 (.fork 3 0x8de82 (.leaf 1) (.leaf 0)) (.leaf 0))
                        (.leaf 0)))
                    (.leaf 0))))))
          (.fork 3 0x5b8d8
            (.fork 4 0x927c (.leaf 0) (.fork 4 0xaae6 (.leaf 0) (.leaf 1)))
            (.leaf 0))))
      (.fork 0 0xc350 (.fork 0 0x61a8 (.leaf 0) (.leaf 0)) (.leaf 0)))
    (.fork 3 0x9eb10
      (.fork 4 0x124f8
        (.fork 0 0xc350
          (.fork 4 0xf424
            (.fork 3 0x5b8d8
              (.fork 0 0x61a8 (.leaf 1) (.leaf 1))
              (.fork 0 0x61a8
                (.fork 3 0x7d1f4 (.leaf 1) (.fork 2 0x13fb (.fork 1 0x3a98 (.leaf 1) (.leaf 0)) (.leaf 0)))
                (.fork 3 0x7d1f4
                  (.leaf 1)
                  (.fork 2 0x13fb
                    (.fork 4 0xdbba (.fork 1 0x3a98 (.leaf 1) (.leaf 0)) (.leaf 1))
                    (.fork 1 0x3a98 (.fork 3 0x8de82 (.leaf 1) (.leaf 0)) (.leaf 0))))))
            (.leaf 1))
          (.fork 3 0x5b8d8
            (.fork 3 0x39fbc (.leaf 1) (.leaf 1))
            (.fork 3 0x7d1f4
              (.leaf 1)
              (.fork 4 0xf424
                (.fork 0 0x124f8
                  (.fork 2 0x13fb
                    (.fork 4 0xdbba (.fork 1 0x3a98 (.leaf 1) (.leaf 0)) (.leaf 1))
                    (.fork 4 0xdbba (.leaf 0) (.fork 1 0x3a98 (.leaf 1) (.leaf 0))))
                  (.fork 2 0x13fb (.fork 4 0xdbba (.leaf 0) (.leaf 1)) (.leaf 0)))
                (.leaf 1)))))
        (.fork 0 0xc350
          (.leaf 1)
          (.fork 4 0x155cc
            (.fork 0 0x124f8
              (.leaf 1)
              (.fork 3 0x5b8d8
                (.fork 3 0x39fbc (.leaf 1) (.fork 4 0x13d62 (.leaf 1) (.leaf 1)))
                (.fork 4 0x13d62
                  (.fork 0 0x155cc
                    (.leaf 1)
                    (.fork 3 0x7d1f4
                      (.fork 4 0x1312d (.leaf 1) (.leaf 1))
                      (.fork 1 0x3a98 (.fork 4 0x1312d (.fork 2 0x13fb (.leaf 1) (.leaf 1)) (.leaf 1)) (.leaf 1))))
                  (.leaf 1))))
            (.leaf 1))))
      (.fork 4 0x124f8
        (.fork 0 0xc350
          (.fork 3 0xe1d48
            (.fork 0 0x61a8
              (.leaf 0)
              (.fork 4 0xf424
                (.fork 3 0xc042c
                  (.fork 2 0x13fb
                    (.fork 4 0xdbba (.leaf 0) (.fork 1 0x3a98 (.leaf 1) (.leaf 0)))
                    (.leaf 0))
                  (.leaf 0))
                (.fork 3 0xc042c
                  (.fork 2 0x13fb (.leaf 1) (.fork 1 0x3a98 (.leaf 1) (.leaf 0)))
                  (.fork 2 0x13fb (.fork 1 0x3a98 (.leaf 1) (.leaf 0)) (.leaf 0)))))
            (.leaf 0))
          (.fork 3 0xe1d48
            (.fork 4 0xf424
              (.fork 0 0x124f8
                (.fork 3 0xc042c
                  (.fork 2 0x13fb
                    (.fork 4 0xdbba (.leaf 0) (.fork 1 0x3a98 (.leaf 1) (.leaf 0)))
                    (.leaf 0))
                  (.leaf 0))
                (.leaf 0))
              (.fork 0 0x124f8
                (.fork 3 0xc042c
                  (.fork 2 0x13fb
                    (.leaf 1)
                    (.fork 1 0x3a98
                      (.leaf 1)
                      (.fork 4 0x10c8e (.leaf 0) (.fork 3 0xaf79e (.leaf 1) (.leaf 0)))))
                  (.fork 2 0x13fb
                    (.fork 1 0x3a98
                      (.leaf 1)
                      (.fork 4 0x10c8e (.leaf 0) (.fork 3 0xd10ba (.leaf 1) (.leaf 0))))
                    (.leaf 0)))
                (.fork 3 0xc042c
                  (.fork 2 0x13fb
                    (.leaf 1)
                    (.fork 1 0x3a98
                      (.leaf 1)
                      (.fork 4 0x10c8e
                        (.leaf 0)
                        (.fork 3 0xaf79e (.leaf 1) (.fork 2 0x157b (.leaf 1) (.leaf 0))))))
                  (.fork 2 0x13fb
                    (.fork 1 0x3a98
                      (.leaf 1)
                      (.fork 4 0x10c8e (.leaf 0) (.fork 4 0x118c3 (.leaf 0) (.leaf 1))))
                    (.fork 4 0x10c8e
                      (.leaf 0)
                      (.fork 1 0x3a98 (.fork 3 0xd10ba (.leaf 1) (.leaf 0)) (.leaf 0)))))))
            (.fork 4 0xf424
              (.leaf 0)
              (.fork 3 0x103664
                (.fork 2 0x13fb
                  (.fork 4 0x10c8e (.leaf 0) (.fork 1 0x3a98 (.leaf 1) (.leaf 0)))
                  (.leaf 0))
                (.leaf 0)))))
        (.fork 0 0xc350
          (.fork 3 0xe1d48
            (.fork 4 0x155cc
              (.fork 0 0x61a8
                (.leaf 0)
                (.fork 3 0xc042c (.leaf 1) (.fork 2 0x13fb (.leaf 1) (.leaf 0))))
              (.leaf 1))
            (.leaf 0))
          (.fork 3 0xe1d48
            (.fork 4 0x155cc
              (.fork 4 0x13d62
                (.fork 0 0x124f8
                  (.fork 3 0xc042c (.leaf 1) (.fork 2 0x13fb (.leaf 1) (.fork 1 0x3a98 (.leaf 1) (.leaf 0))))
                  (.fork 3 0xc042c
                    (.fork 4 0x1312d (.leaf 1) (.leaf 1))
                    (.fork 2 0x13fb
                      (.leaf 1)
                      (.fork 1 0x3a98 (.leaf 1) (.fork 3 0xd10ba (.leaf 1) (.leaf 0))))))
                (.leaf 1))
              (.leaf 1))
            (.fork 4 0x155cc
              (.fork 0 0x124f8
                (.fork 3 0x103664 (.fork 2 0x13fb (.fork 1 0x3a98 (.leaf 1) (.leaf 0)) (.leaf 0)) (.leaf 0))
                (.fork 3 0x103664
                  (.fork 2 0x13fb
                    (.fork 4 0x13d62
                      (.fork 1 0x3a98 (.leaf 1) (.fork 3 0xf29d6 (.leaf 1) (.leaf 0)))
                      (.leaf 1))
                    (.fork 4 0x13d62 (.leaf 0) (.fork 1 0x3a98 (.leaf 1) (.leaf 0))))
                  (.fork 2 0x13fb
                    (.fork 1 0x3a98 (.fork 3 0x1142f2 (.leaf 1) (.leaf 0)) (.leaf 0))
                    (.leaf 0))))
              (.fork 2 0x13fb (.leaf 1) (.leaf 0))))))))
lemma checked11 : tree11.run check1 ![(0,0x186a0),(0,0x7530),(0x10fb,0x16fb),(0x186a0,0x124f80),(0,0x186a0)] = true := by decide +kernel
def tree12 : Tree 5 :=
  (Bits.readTree 2 0x20249f0a000100c3505)
lemma checked12 : tree12.run (fun B _ => berry10 B) ![(0,0x186a0),(0,0x7530),(0x10fb,0x16fb),(0x124f80,0x124f80),(0,0x186a0)] = true := by decide +kernel
theorem good1 : Good field1 := by
  refine ⟨by norm_num [field1],by norm_num [field1],by norm_num [field1],by norm_num [field1],
    by norm_num [field1],by norm_num [field1],?_⟩
  intro d h E s x ld ud nh uh ns us nx ux
  obtain ⟨t,⟨nt,ut⟩,ht⟩ := affine_unit (u:=0) (v:=1-s) (y:=x) ⟨nx,ux⟩
  rw [show x=t*(1-s) by linarith only [ht]]
  norm_num [field1] at ld ud nh uh
  constructor
  · intro e ue
    rcases e with rfl|e
    · have ok : Inside 0x186a0 ![(0,0x186a0),(0,0x7530),(0x10fb,0x16fb),(0,0),(0,0x186a0)] ![t,h,d,0,s] := by
        intro i;fin_cases i <;> norm_num <;> constructor <;> linarith only [nt,ut,ld,ud,nh,uh,ns,us]
      exact Tree.good (P:=fun u => yes field1 (u 2) (u 1) (u 3) (u 4) (u 0*(1-u 4)))
        sound1 _ ok checked10
    have ok : Inside 0x186a0 ![(0,0x186a0),(0,0x7530),(0x10fb,0x16fb),(0x186a0,0x124f80),(0,0x186a0)] ![t,h,d,E,s] := by
      intro i;fin_cases i <;> norm_num <;> constructor <;> linarith only [nt,ut,ld,ud,nh,uh,ns,us,e,ue]
    exact Tree.good (P:=fun u => yes field1 (u 2) (u 1) (u 3) (u 4) (u 0*(1-u 4)))
      sound1 _ ok checked11
  have ok : Inside 0x186a0 ![(0,0x186a0),(0,0x7530),(0x10fb,0x16fb),(0x124f80,0x124f80),(0,0x186a0)] ![t,h,d,12,s] := by
    intro i;fin_cases i <;> norm_num <;> constructor <;> linarith only [nt,ut,ld,ud,nh,uh,ns,us]
  exact Tree.good (P:=fun u => 0 ≤ poly field1 (u 2) (u 1) (u 3) (u 4) (u 0*(1-u 4)))
    (f:=fun B _ => berry10 B) (fun u B _ h => berry10_ok u B h) _ ok checked12
def berry20 (B : Block 5) : Bool :=
  let b := 167
  let a0 := IntWord.const 1
  let a1 := IntWord.aff b 15 (B 2).1 (B 2).2
  let a2 := a0.times (IntWord.const 0x186a0)
  let a3 := a2.bump b 15
  let a4 := a3.minus a1
  let a5 := a4.times a4
  let a6 := IntWord.const 79
  let a7 := a6.times a1
  let a8 := IntWord.aff b 1 (B 4).1 (B 4).2
  let a9 := a7.times a8
  let a10 := IntWord.const 47
  let a11 := a10.times a1
  let a12 := IntWord.aff b 75 (B 1).1 (B 1).2
  let a13 := a11.times a12
  let a14 := IntWord.aff b 5 (B 3).1 (B 3).2
  let a15 := a13.times a14
  let a16 := a9.times (IntWord.const 0xc350)
  let a17 := a16.bump b 75
  let a18 := a17.bump b 5
  let a19 := a15.bump b 1
  let a20 := a18.plus a19
  let a21 := a7.times a1
  let a22 := IntWord.const 17
  let a23 := a22.times (IntWord.const 0x2710)
  let a24 := a23.bump b 75
  let a25 := a24.plus a12
  let a26 := a21.times a25
  let a27 := a26.times a14
  let a28 := a20.times (IntWord.const 0x30d40)
  let a29 := a28.bump b 15
  let a30 := a27.bump b 1
  let a31 := a29.plus a30
  let a32 := IntWord.const 21
  let a33 := a2.bump b 1
  let a34 := a33.minus a8
  let a35 := a32.times a34
  let a36 := IntWord.aff b 150 (B 0).1 (B 0).2
  let a37 := a36.times a34
  let a38 := a35.times a37
  let a39 := a38.times a37
  let a40 := a31.times (IntWord.const 0x7d0)
  let a41 := a40.bump b 150
  let a42 := a41.bump b 150
  let a43 := a42.bump b 1
  let a44 := a43.bump b 1
  let a45 := a39.bump b 75
  let a46 := a45.bump b 15
  let a47 := a46.bump b 15
  let a48 := a47.bump b 5
  let a49 := a44.plus a48
  let a50 := IntWord.const 0x2871
  let a51 := a50.times (IntWord.const 500)
  let a52 := a51.bump b 15
  let a53 := a7.plus a52
  let a54 := IntWord.const 0x5ab
  let a55 := IntWord.const 1
  let a56 := a55.times (IntWord.const 0xc350)
  let a57 := a56.bump b 1
  let a58 := a8.minus a57
  let a59 := a54.times a58
  let a60 := a53.times (IntWord.const 10)
  let a61 := a60.bump b 1
  let a62 := a59.bump b 15
  let a63 := a61.plus a62
  let a64 := IntWord.const 763
  let a65 := a58.times a58
  let a66 := a65.times a58
  let a67 := a64.times a66
  let a68 := a63.times (IntWord.const 0x1dcd6500)
  let a69 := a68.bump b 1
  let a70 := a69.bump b 1
  let a71 := a67.bump b 15
  let a72 := a70.plus a71
  let a73 := a37.times a72
  let a74 := a49.times (IntWord.const 25)
  let a75 := a74.bump b 1
  let a76 := a73.bump b 150
  let a77 := a76.bump b 75
  let a78 := a77.bump b 15
  let a79 := a78.bump b 5
  let a80 := a75.minus a79
  let a81 := a5.times a80
  let a82 := IntWord.const 17
  let a83 := a82.times a4
  let a84 := a83.times a1
  let a85 := a84.times a1
  let a86 := a14.times a14
  let a87 := a14.times (IntWord.const 0x186a0)
  let a88 := a87.bump b 5
  let a89 := a86.minus a88
  let a90 := a85.times a89
  let a91 := a81.bump b 5
  let a92 := a90.times (IntWord.const 0x5d21dba00)
  let a93 := a92.bump b 150
  let a94 := a93.bump b 150
  let a95 := a94.bump b 75
  let a96 := a95.bump b 15
  let a97 := a96.bump b 1
  let a98 := a97.bump b 1
  let a99 := a98.bump b 1
  let a100 := a99.bump b 1
  let a101 := a91.plus a100
  let a102 := a1.times a14
  let a103 := a4.times (IntWord.const 0x186a0)
  let a104 := a103.bump b 5
  let a105 := a104.minus a102
  let a106 := a105.times a105
  let a107 := a37.times a106
  let a108 := a107.times (IntWord.const 0x4c4b40)
  let a109 := a108.bump b 150
  let a110 := a109.bump b 75
  let a111 := a110.bump b 15
  let a112 := a111.bump b 15
  let a113 := a112.bump b 1
  let a114 := a113.bump b 1
  let a115 := a114.bump b 1
  let a116 := a101.minus a115
  IntWord.pass b 450 a116
lemma berry20_ok : Proves 5 0x186a0 berry20 (fun u => 0 ≤ (1-u 2)*(1-u 2)*(0.79*u 2*u 4+0.94*u 2*u 1*u 3+0.79*u 2*u 2*(1.7+u 1)*u 3+10.5*(1-u 4)*(u 0*(1-u 4))*(u 0*(1-u 4))-u 0*(1-u 4)*(0.79*u 2+0.51765+1.451*(u 4-0.5)+15.26*((u 4-0.5)*(u 4-0.5)*(u 4-0.5))))+0.85*(1-u 2)*u 2*u 2*(u 3*u 3-u 3)-u 0*(1-u 4)*((1-u 2-u 2*u 3)*(1-u 2-u 2*u 3))) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![150,75,15,5,1]
  let b := 167
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := hr 2
  have p2 := p0.scale 0x186a0
  have p3 := p2.lift 2
  have p4 := p3.sub p1 (by decide +kernel)
  have p5 := p4.mul p4
  have p6 := QR.atom (x:=t) (s:=s) (b:=b) 79 100 0.79 (by norm_num)
  have p7 := p6.mul p1
  have p8 := hr 4
  have p9 := p7.mul p8
  have p10 := QR.atom (x:=t) (s:=s) (b:=b) 47 50 0.94 (by norm_num)
  have p11 := p10.mul p1
  have p12 := hr 1
  have p13 := p11.mul p12
  have p14 := hr 3
  have p15 := p13.mul p14
  have p16 := p9.scale 0xc350
  have p17 := p16.lift 1
  have p18 := p17.lift 3
  have p19 := p15.lift 4
  have p20 := p18.add p19 (by decide +kernel)
  have p21 := p7.mul p1
  have p22 := QR.atom (x:=t) (s:=s) (b:=b) 17 10 1.7 (by norm_num)
  have p23 := p22.scale 0x2710
  have p24 := p23.lift 1
  have p25 := p24.add p12 (by decide +kernel)
  have p26 := p21.mul p25
  have p27 := p26.mul p14
  have p28 := p20.scale 0x30d40
  have p29 := p28.lift 2
  have p30 := p27.lift 4
  have p31 := p29.add p30 (by decide +kernel)
  have p32 := QR.atom (x:=t) (s:=s) (b:=b) 21 2 10.5 (by norm_num)
  have p33 := p2.lift 4
  have p34 := p33.sub p8 (by decide +kernel)
  have p35 := p32.mul p34
  have p36 := hr 0
  have p37 := p36.mul p34
  have p38 := p35.mul p37
  have p39 := p38.mul p37
  have p40 := p31.scale 0x7d0
  have p41 := p40.lift 0
  have p42 := p41.lift 0
  have p43 := p42.lift 4
  have p44 := p43.lift 4
  have p45 := p39.lift 1
  have p46 := p45.lift 2
  have p47 := p46.lift 2
  have p48 := p47.lift 3
  have p49 := p44.add p48 (by decide +kernel)
  have p50 := QR.atom (x:=t) (s:=s) (b:=b) 0x2871 0x4e20 0.51765 (by norm_num)
  have p51 := p50.scale 500
  have p52 := p51.lift 2
  have p53 := p7.add p52 (by decide +kernel)
  have p54 := QR.atom (x:=t) (s:=s) (b:=b) 0x5ab 1000 1.451 (by norm_num)
  have p55 := QR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p56 := p55.scale 0xc350
  have p57 := p56.lift 4
  have p58 := p8.sub p57 (by decide +kernel)
  have p59 := p54.mul p58
  have p60 := p53.scale 10
  have p61 := p60.lift 4
  have p62 := p59.lift 2
  have p63 := p61.add p62 (by decide +kernel)
  have p64 := QR.atom (x:=t) (s:=s) (b:=b) 763 50 15.26 (by norm_num)
  have p65 := p58.mul p58
  have p66 := p65.mul p58
  have p67 := p64.mul p66
  have p68 := p63.scale 0x1dcd6500
  have p69 := p68.lift 4
  have p70 := p69.lift 4
  have p71 := p67.lift 2
  have p72 := p70.add p71 (by decide +kernel)
  have p73 := p37.mul p72
  have p74 := p49.scale 25
  have p75 := p74.lift 4
  have p76 := p73.lift 0
  have p77 := p76.lift 1
  have p78 := p77.lift 2
  have p79 := p78.lift 3
  have p80 := p75.sub p79 (by decide +kernel)
  have p81 := p5.mul p80
  have p82 := QR.atom (x:=t) (s:=s) (b:=b) 17 20 0.85 (by norm_num)
  have p83 := p82.mul p4
  have p84 := p83.mul p1
  have p85 := p84.mul p1
  have p86 := p14.mul p14
  have p87 := p14.scale 0x186a0
  have p88 := p87.lift 3
  have p89 := p86.sub p88 (by decide +kernel)
  have p90 := p85.mul p89
  have p91 := p81.lift 3
  have p92 := p90.scale 0x5d21dba00
  have p93 := p92.lift 0
  have p94 := p93.lift 0
  have p95 := p94.lift 1
  have p96 := p95.lift 2
  have p97 := p96.lift 4
  have p98 := p97.lift 4
  have p99 := p98.lift 4
  have p100 := p99.lift 4
  have p101 := p91.add p100 (by decide +kernel)
  have p102 := p1.mul p14
  have p103 := p4.scale 0x186a0
  have p104 := p103.lift 3
  have p105 := p104.sub p102 (by decide +kernel)
  have p106 := p105.mul p105
  have p107 := p37.mul p106
  have p108 := p107.scale 0x4c4b40
  have p109 := p108.lift 0
  have p110 := p109.lift 1
  have p111 := p110.lift 2
  have p112 := p111.lift 2
  have p113 := p112.lift 4
  have p114 := p113.lift 4
  have p115 := p114.lift 4
  have p116 := p101.sub p115 (by decide +kernel)
  refine p116.yes (m:=450) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=150) rfl ?_
  refine Grid.next (n:=75) rfl ?_
  refine Grid.next (n:=15) rfl ?_
  refine Grid.next (n:=5) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _
def berry21 (B : Block 5) : Bool :=
  let b := 89
  let a0 := IntWord.const 1
  let a1 := IntWord.aff b 4 (B 2).1 (B 2).2
  let a2 := a0.times (IntWord.const 0x186a0)
  let a3 := a2.bump b 4
  let a4 := a3.minus a1
  let a5 := IntWord.aff b 1 (B 4).1 (B 4).2
  let a6 := IntWord.aff b 2 (B 3).1 (B 3).2
  let a7 := a2.bump b 2
  let a8 := a7.plus a6
  let a9 := a1.times a8
  let a10 := a5.times (IntWord.const 0x186a0)
  let a11 := a10.bump b 4
  let a12 := a11.bump b 2
  let a13 := a9.bump b 1
  let a14 := a12.minus a13
  let a15 := a4.times a14
  let a16 := IntWord.aff b 12 (B 1).1 (B 1).2
  let a17 := a1.times a16
  let a18 := a15.bump b 12
  let a19 := a17.times (IntWord.const 0x186a0)
  let a20 := a19.bump b 4
  let a21 := a20.bump b 2
  let a22 := a21.bump b 1
  let a23 := a18.minus a22
  let a24 := IntWord.const 2
  let a25 := a24.times a1
  let a26 := a3.minus a25
  let a27 := a1.times a26
  let a28 := a27.times a16
  let a29 := a28.times a8
  let a30 := a23.times (IntWord.const 0x186a0)
  let a31 := a29.bump b 1
  let a32 := a30.minus a31
  IntWord.pass b 24 a32
lemma berry21_ok : Proves 5 0x186a0 berry21 (fun u => 0 ≤ (1-u 2)*(u 4-u 2*(1+u 3))-u 2*u 1-u 2*(1-2*u 2)*u 1*(1+u 3)) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![24,12,4,2,1]
  let b := 89
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := hr 2
  have p2 := p0.scale 0x186a0
  have p3 := p2.lift 2
  have p4 := p3.sub p1 (by decide +kernel)
  have p5 := hr 4
  have p6 := hr 3
  have p7 := p2.lift 3
  have p8 := p7.add p6 (by decide +kernel)
  have p9 := p1.mul p8
  have p10 := p5.scale 0x186a0
  have p11 := p10.lift 2
  have p12 := p11.lift 3
  have p13 := p9.lift 4
  have p14 := p12.sub p13 (by decide +kernel)
  have p15 := p4.mul p14
  have p16 := hr 1
  have p17 := p1.mul p16
  have p18 := p15.lift 1
  have p19 := p17.scale 0x186a0
  have p20 := p19.lift 2
  have p21 := p20.lift 3
  have p22 := p21.lift 4
  have p23 := p18.sub p22 (by decide +kernel)
  have p24 := QR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p25 := p24.mul p1
  have p26 := p3.sub p25 (by decide +kernel)
  have p27 := p1.mul p26
  have p28 := p27.mul p16
  have p29 := p28.mul p8
  have p30 := p23.scale 0x186a0
  have p31 := p29.lift 4
  have p32 := p30.sub p31 (by decide +kernel)
  refine p32.yes (m:=24) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=24) rfl ?_
  refine Grid.next (n:=12) rfl ?_
  refine Grid.next (n:=4) rfl ?_
  refine Grid.next (n:=2) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _
def berry22 (B : Block 5) : Bool :=
  let b := 237
  let a0 := IntWord.const 1
  let a1 := IntWord.const 2
  let a2 := IntWord.aff b 20 (B 2).1 (B 2).2
  let a3 := a1.times a2
  let a4 := a0.times (IntWord.const 0x186a0)
  let a5 := a4.bump b 20
  let a6 := a5.minus a3
  let a7 := a5.minus a2
  let a8 := a6.times a7
  let a9 := IntWord.const 67
  let a10 := IntWord.const 39
  let a11 := IntWord.aff b 140 (B 1).1 (B 1).2
  let a12 := a10.times a11
  let a13 := a9.times (IntWord.const 0x7d00)
  let a14 := a13.bump b 140
  let a15 := a14.minus a12
  let a16 := a2.times a15
  let a17 := IntWord.aff b 5 (B 3).1 (B 3).2
  let a18 := a16.times a17
  let a19 := a8.times (IntWord.const 0x3d0900)
  let a20 := a19.bump b 140
  let a21 := a20.bump b 5
  let a22 := a18.bump b 20
  let a23 := a21.plus a22
  let a24 := a7.times a7
  let a25 := IntWord.const 79
  let a26 := a25.times a2
  let a27 := IntWord.aff b 1 (B 4).1 (B 4).2
  let a28 := a26.times a27
  let a29 := IntWord.const 47
  let a30 := a29.times a2
  let a31 := a30.times a11
  let a32 := a31.times a17
  let a33 := a28.times (IntWord.const 0xc350)
  let a34 := a33.bump b 140
  let a35 := a34.bump b 5
  let a36 := a32.bump b 1
  let a37 := a35.plus a36
  let a38 := a26.times a2
  let a39 := IntWord.const 17
  let a40 := a39.times (IntWord.const 0x2710)
  let a41 := a40.bump b 140
  let a42 := a41.plus a11
  let a43 := a38.times a42
  let a44 := a43.times a17
  let a45 := a37.times (IntWord.const 0x30d40)
  let a46 := a45.bump b 20
  let a47 := a44.bump b 1
  let a48 := a46.plus a47
  let a49 := IntWord.const 21
  let a50 := a4.bump b 1
  let a51 := a50.minus a27
  let a52 := a49.times a51
  let a53 := IntWord.aff b 420 (B 0).1 (B 0).2
  let a54 := a53.times a51
  let a55 := a52.times a54
  let a56 := a55.times a54
  let a57 := a48.times (IntWord.const 0x7d0)
  let a58 := a57.bump b 420
  let a59 := a58.bump b 420
  let a60 := a59.bump b 1
  let a61 := a60.bump b 1
  let a62 := a56.bump b 140
  let a63 := a62.bump b 20
  let a64 := a63.bump b 20
  let a65 := a64.bump b 5
  let a66 := a61.plus a65
  let a67 := IntWord.const 0x2871
  let a68 := a67.times (IntWord.const 500)
  let a69 := a68.bump b 20
  let a70 := a26.plus a69
  let a71 := IntWord.const 0x5ab
  let a72 := IntWord.const 1
  let a73 := a72.times (IntWord.const 0xc350)
  let a74 := a73.bump b 1
  let a75 := a27.minus a74
  let a76 := a71.times a75
  let a77 := a70.times (IntWord.const 10)
  let a78 := a77.bump b 1
  let a79 := a76.bump b 20
  let a80 := a78.plus a79
  let a81 := IntWord.const 763
  let a82 := a75.times a75
  let a83 := a82.times a75
  let a84 := a81.times a83
  let a85 := a80.times (IntWord.const 0x1dcd6500)
  let a86 := a85.bump b 1
  let a87 := a86.bump b 1
  let a88 := a84.bump b 20
  let a89 := a87.plus a88
  let a90 := a54.times a89
  let a91 := a66.times (IntWord.const 25)
  let a92 := a91.bump b 1
  let a93 := a90.bump b 420
  let a94 := a93.bump b 140
  let a95 := a94.bump b 20
  let a96 := a95.bump b 5
  let a97 := a92.minus a96
  let a98 := a24.times a97
  let a99 := IntWord.const 17
  let a100 := a99.times a7
  let a101 := a100.times a2
  let a102 := a101.times a2
  let a103 := a17.times a17
  let a104 := a17.times (IntWord.const 0x186a0)
  let a105 := a104.bump b 5
  let a106 := a103.minus a105
  let a107 := a102.times a106
  let a108 := a98.bump b 5
  let a109 := a107.times (IntWord.const 0x5d21dba00)
  let a110 := a109.bump b 420
  let a111 := a110.bump b 420
  let a112 := a111.bump b 140
  let a113 := a112.bump b 20
  let a114 := a113.bump b 1
  let a115 := a114.bump b 1
  let a116 := a115.bump b 1
  let a117 := a116.bump b 1
  let a118 := a108.plus a117
  let a119 := a2.times a17
  let a120 := a7.times (IntWord.const 0x186a0)
  let a121 := a120.bump b 5
  let a122 := a121.minus a119
  let a123 := a122.times a122
  let a124 := a54.times a123
  let a125 := a124.times (IntWord.const 0x4c4b40)
  let a126 := a125.bump b 420
  let a127 := a126.bump b 140
  let a128 := a127.bump b 20
  let a129 := a128.bump b 20
  let a130 := a129.bump b 1
  let a131 := a130.bump b 1
  let a132 := a131.bump b 1
  let a133 := a118.minus a132
  let a134 := a23.times a133
  let a135 := a10.times a6
  let a136 := a4.bump b 5
  let a137 := a136.plus a17
  let a138 := a2.times a137
  let a139 := a27.times (IntWord.const 0x186a0)
  let a140 := a139.bump b 20
  let a141 := a140.bump b 5
  let a142 := a138.bump b 1
  let a143 := a141.minus a142
  let a144 := a7.times a143
  let a145 := a2.times a11
  let a146 := a144.bump b 140
  let a147 := a145.times (IntWord.const 0x186a0)
  let a148 := a147.bump b 20
  let a149 := a148.bump b 5
  let a150 := a149.bump b 1
  let a151 := a146.minus a150
  let a152 := a2.times a6
  let a153 := a152.times a11
  let a154 := a153.times a137
  let a155 := a151.times (IntWord.const 0x186a0)
  let a156 := a154.bump b 1
  let a157 := a155.minus a156
  let a158 := a135.times a157
  let a159 := a158.times a157
  let a160 := a159.times (IntWord.const 0x4c4b40)
  let a161 := a160.bump b 420
  let a162 := a161.bump b 420
  let a163 := a162.bump b 20
  let a164 := a163.bump b 5
  let a165 := a164.bump b 1
  let a166 := a165.bump b 1
  let a167 := a134.plus a166
  IntWord.pass b 0x4ec a167
lemma berry22_ok : Proves 5 0x186a0 berry22 (fun u => 0 ≤ ((1-2*u 2)*(1-u 2)+u 2*(0.536-0.975*u 1)*u 3)*((1-u 2)*(1-u 2)*(0.79*u 2*u 4+0.94*u 2*u 1*u 3+0.79*u 2*u 2*(1.7+u 1)*u 3+10.5*(1-u 4)*(u 0*(1-u 4))*(u 0*(1-u 4))-u 0*(1-u 4)*(0.79*u 2+0.51765+1.451*(u 4-0.5)+15.26*((u 4-0.5)*(u 4-0.5)*(u 4-0.5))))+0.85*(1-u 2)*u 2*u 2*(u 3*u 3-u 3)-u 0*(1-u 4)*((1-u 2-u 2*u 3)*(1-u 2-u 2*u 3)))+0.975*(1-2*u 2)*((1-u 2)*(u 4-u 2*(1+u 3))-u 2*u 1-u 2*(1-2*u 2)*u 1*(1+u 3))*((1-u 2)*(u 4-u 2*(1+u 3))-u 2*u 1-u 2*(1-2*u 2)*u 1*(1+u 3))) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![420,140,20,5,1]
  let b := 237
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := QR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p2 := hr 2
  have p3 := p1.mul p2
  have p4 := p0.scale 0x186a0
  have p5 := p4.lift 2
  have p6 := p5.sub p3 (by decide +kernel)
  have p7 := p5.sub p2 (by decide +kernel)
  have p8 := p6.mul p7
  have p9 := QR.atom (x:=t) (s:=s) (b:=b) 67 125 0.536 (by norm_num)
  have p10 := QR.atom (x:=t) (s:=s) (b:=b) 39 40 0.975 (by norm_num)
  have p11 := hr 1
  have p12 := p10.mul p11
  have p13 := p9.scale 0x7d00
  have p14 := p13.lift 1
  have p15 := p14.sub p12 (by decide +kernel)
  have p16 := p2.mul p15
  have p17 := hr 3
  have p18 := p16.mul p17
  have p19 := p8.scale 0x3d0900
  have p20 := p19.lift 1
  have p21 := p20.lift 3
  have p22 := p18.lift 2
  have p23 := p21.add p22 (by decide +kernel)
  have p24 := p7.mul p7
  have p25 := QR.atom (x:=t) (s:=s) (b:=b) 79 100 0.79 (by norm_num)
  have p26 := p25.mul p2
  have p27 := hr 4
  have p28 := p26.mul p27
  have p29 := QR.atom (x:=t) (s:=s) (b:=b) 47 50 0.94 (by norm_num)
  have p30 := p29.mul p2
  have p31 := p30.mul p11
  have p32 := p31.mul p17
  have p33 := p28.scale 0xc350
  have p34 := p33.lift 1
  have p35 := p34.lift 3
  have p36 := p32.lift 4
  have p37 := p35.add p36 (by decide +kernel)
  have p38 := p26.mul p2
  have p39 := QR.atom (x:=t) (s:=s) (b:=b) 17 10 1.7 (by norm_num)
  have p40 := p39.scale 0x2710
  have p41 := p40.lift 1
  have p42 := p41.add p11 (by decide +kernel)
  have p43 := p38.mul p42
  have p44 := p43.mul p17
  have p45 := p37.scale 0x30d40
  have p46 := p45.lift 2
  have p47 := p44.lift 4
  have p48 := p46.add p47 (by decide +kernel)
  have p49 := QR.atom (x:=t) (s:=s) (b:=b) 21 2 10.5 (by norm_num)
  have p50 := p4.lift 4
  have p51 := p50.sub p27 (by decide +kernel)
  have p52 := p49.mul p51
  have p53 := hr 0
  have p54 := p53.mul p51
  have p55 := p52.mul p54
  have p56 := p55.mul p54
  have p57 := p48.scale 0x7d0
  have p58 := p57.lift 0
  have p59 := p58.lift 0
  have p60 := p59.lift 4
  have p61 := p60.lift 4
  have p62 := p56.lift 1
  have p63 := p62.lift 2
  have p64 := p63.lift 2
  have p65 := p64.lift 3
  have p66 := p61.add p65 (by decide +kernel)
  have p67 := QR.atom (x:=t) (s:=s) (b:=b) 0x2871 0x4e20 0.51765 (by norm_num)
  have p68 := p67.scale 500
  have p69 := p68.lift 2
  have p70 := p26.add p69 (by decide +kernel)
  have p71 := QR.atom (x:=t) (s:=s) (b:=b) 0x5ab 1000 1.451 (by norm_num)
  have p72 := QR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p73 := p72.scale 0xc350
  have p74 := p73.lift 4
  have p75 := p27.sub p74 (by decide +kernel)
  have p76 := p71.mul p75
  have p77 := p70.scale 10
  have p78 := p77.lift 4
  have p79 := p76.lift 2
  have p80 := p78.add p79 (by decide +kernel)
  have p81 := QR.atom (x:=t) (s:=s) (b:=b) 763 50 15.26 (by norm_num)
  have p82 := p75.mul p75
  have p83 := p82.mul p75
  have p84 := p81.mul p83
  have p85 := p80.scale 0x1dcd6500
  have p86 := p85.lift 4
  have p87 := p86.lift 4
  have p88 := p84.lift 2
  have p89 := p87.add p88 (by decide +kernel)
  have p90 := p54.mul p89
  have p91 := p66.scale 25
  have p92 := p91.lift 4
  have p93 := p90.lift 0
  have p94 := p93.lift 1
  have p95 := p94.lift 2
  have p96 := p95.lift 3
  have p97 := p92.sub p96 (by decide +kernel)
  have p98 := p24.mul p97
  have p99 := QR.atom (x:=t) (s:=s) (b:=b) 17 20 0.85 (by norm_num)
  have p100 := p99.mul p7
  have p101 := p100.mul p2
  have p102 := p101.mul p2
  have p103 := p17.mul p17
  have p104 := p17.scale 0x186a0
  have p105 := p104.lift 3
  have p106 := p103.sub p105 (by decide +kernel)
  have p107 := p102.mul p106
  have p108 := p98.lift 3
  have p109 := p107.scale 0x5d21dba00
  have p110 := p109.lift 0
  have p111 := p110.lift 0
  have p112 := p111.lift 1
  have p113 := p112.lift 2
  have p114 := p113.lift 4
  have p115 := p114.lift 4
  have p116 := p115.lift 4
  have p117 := p116.lift 4
  have p118 := p108.add p117 (by decide +kernel)
  have p119 := p2.mul p17
  have p120 := p7.scale 0x186a0
  have p121 := p120.lift 3
  have p122 := p121.sub p119 (by decide +kernel)
  have p123 := p122.mul p122
  have p124 := p54.mul p123
  have p125 := p124.scale 0x4c4b40
  have p126 := p125.lift 0
  have p127 := p126.lift 1
  have p128 := p127.lift 2
  have p129 := p128.lift 2
  have p130 := p129.lift 4
  have p131 := p130.lift 4
  have p132 := p131.lift 4
  have p133 := p118.sub p132 (by decide +kernel)
  have p134 := p23.mul p133
  have p135 := p10.mul p6
  have p136 := p4.lift 3
  have p137 := p136.add p17 (by decide +kernel)
  have p138 := p2.mul p137
  have p139 := p27.scale 0x186a0
  have p140 := p139.lift 2
  have p141 := p140.lift 3
  have p142 := p138.lift 4
  have p143 := p141.sub p142 (by decide +kernel)
  have p144 := p7.mul p143
  have p145 := p2.mul p11
  have p146 := p144.lift 1
  have p147 := p145.scale 0x186a0
  have p148 := p147.lift 2
  have p149 := p148.lift 3
  have p150 := p149.lift 4
  have p151 := p146.sub p150 (by decide +kernel)
  have p152 := p2.mul p6
  have p153 := p152.mul p11
  have p154 := p153.mul p137
  have p155 := p151.scale 0x186a0
  have p156 := p154.lift 4
  have p157 := p155.sub p156 (by decide +kernel)
  have p158 := p135.mul p157
  have p159 := p158.mul p157
  have p160 := p159.scale 0x4c4b40
  have p161 := p160.lift 0
  have p162 := p161.lift 0
  have p163 := p162.lift 2
  have p164 := p163.lift 3
  have p165 := p164.lift 4
  have p166 := p165.lift 4
  have p167 := p134.add p166 (by decide +kernel)
  refine p167.yes (m:=0x4ec) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=420) rfl ?_
  refine Grid.next (n:=140) rfl ?_
  refine Grid.next (n:=20) rfl ?_
  refine Grid.next (n:=5) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _
def check2 (B : Block 5) (n : ℕ) :=
  if n=0 then berry20 B else berry21 B && berry22 B
lemma sound2 (u : Fin 5 → ℝ) (B : Block 5) (n : ℕ) (h : Inside 0x186a0 B u)
    (ok : check2 B n = true) : yes field2 (u 2) (u 1) (u 3) (u 4) (u 0*(1-u 4)) := by
  unfold check2 at ok
  split at ok
  · exact Or.inl (berry20_ok u B h ok)
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
  exact Or.inr ⟨berry21_ok u B h a,berry22_ok u B h b⟩
def tree20 : Tree 5 :=
  (Bits.readTree 14 0x108420000a00c3502006c0186a0200ce0249f0b08420000a0061a8308420000a00493e308000280124f8801b0009849c00014028de8a0000a0030d4201f400f424a02560061a8202b80124f8a037c00c350203de0186a0308420000a003d083000050014103006700249f180002800c350c2100005000c351003600186a1006700557358420000a00186a2006c0030d4200ce0146f4508000280124f8c000140061a86108000280061a8801b000c3508033802ab9ac20000a0030d42006c0146f4402b80026127084000140030d46100005000c35100360013093009800186a100c900493e5046c0030d4180061a8c0030d440074004c24c01980061a84000200493ea017e0061a82000100186a501180030d4505e10061a81060d00c350106390061a85088500c3505)
lemma checked20 : tree20.run check2 ![(0,0x186a0),(0x7530,0xd1c4),(0x10fb,0x1518),(0,0),(0,0x186a0)] = true := by decide +kernel
def tree21 : Tree 5 :=
  (Bits.readTree 15 0x80aae62c20000a00261270000500a37a28000286885d2003100098498047009eb12c20000a0146f45000050af79e48000280098498049809eb1280620602162420000a15ef3c90000500130930062013d62500930c042c400bf0124f8102c60155cc502f70e1d48400008061a80c00014028de8800c42bde79000020249f0300005001309300008086472807406021620000403d09140504387521000020186a0203340249f0b08420000a0fa3e88006c027ac4b0840001412b129000d804f58960000a073f78801300b71b09000050124f81015c0155cc5800028061a80c20000a11bd0490000500130930062010c8e58000283e8fa240000201b774a00640fa3e8800bc01e848b08000281cfde2001b02dc6c2420000a0026126006202191ca00010061a818000283e8fa2420000a0026126006201b774a00c40fa3e8900000806ddd2801903e8fa2002f0030d40808c007a122c20000a00c3502006c0b71b0804cc0186a0208840249f0a0c5813d620900c35018000281cfde2000040249f14017816e361200c3503080002825625200188055732c000140e7ef1210000504ac4a4800028256252001880186a0c20000a0061a82006c073f78801e00155cca024200c350300000803d092801901cfde2400c35061000050030d41800028149972420000a0030d42006c05265c90800c350c20000a0030d42006c05265c800fe00dbbaa01600026126027c0061a82033600f424a03fa073f788048c00c350205a00124f8a09b80b71b080a4a0186a0300000802ab9a80190051bd1002f014997200450009849800040124f9400020030d420220073f78802780061a8200010030d45019505b8d8401c10061a8101ed00c350102190061a85082009eb104086900c3505)
lemma checked21 : tree21.run check2 ![(0,0x186a0),(0x7530,0xd1c4),(0x10fb,0x1518),(0x186a0,0x124f80),(0,0x186a0)] = true := by decide +kernel
def tree22 : Tree 5 :=
  (Bits.readTree 1 0x100c3505)
lemma checked22 : tree22.run (fun B _ => berry20 B) ![(0,0x186a0),(0x7530,0xd1c4),(0x10fb,0x1518),(0x124f80,0x124f80),(0,0x186a0)] = true := by decide +kernel
theorem good2 : Good field2 := by
  refine ⟨by norm_num [field2],by norm_num [field2],by norm_num [field2],by norm_num [field2],
    by norm_num [field2],by norm_num [field2],?_⟩
  intro d h E s x ld ud nh uh ns us nx ux
  obtain ⟨t,⟨nt,ut⟩,ht⟩ := affine_unit (u:=0) (v:=1-s) (y:=x) ⟨nx,ux⟩
  rw [show x=t*(1-s) by linarith only [ht]]
  norm_num [field2] at ld ud nh uh
  constructor
  · intro e ue
    rcases e with rfl|e
    · have ok : Inside 0x186a0 ![(0,0x186a0),(0x7530,0xd1c4),(0x10fb,0x1518),(0,0),(0,0x186a0)] ![t,h,d,0,s] := by
        intro i;fin_cases i <;> norm_num <;> constructor <;> linarith only [nt,ut,ld,ud,nh,uh,ns,us]
      exact Tree.good (P:=fun u => yes field2 (u 2) (u 1) (u 3) (u 4) (u 0*(1-u 4)))
        sound2 _ ok checked20
    have ok : Inside 0x186a0 ![(0,0x186a0),(0x7530,0xd1c4),(0x10fb,0x1518),(0x186a0,0x124f80),(0,0x186a0)] ![t,h,d,E,s] := by
      intro i;fin_cases i <;> norm_num <;> constructor <;> linarith only [nt,ut,ld,ud,nh,uh,ns,us,e,ue]
    exact Tree.good (P:=fun u => yes field2 (u 2) (u 1) (u 3) (u 4) (u 0*(1-u 4)))
      sound2 _ ok checked21
  have ok : Inside 0x186a0 ![(0,0x186a0),(0x7530,0xd1c4),(0x10fb,0x1518),(0x124f80,0x124f80),(0,0x186a0)] ![t,h,d,12,s] := by
    intro i;fin_cases i <;> norm_num <;> constructor <;> linarith only [nt,ut,ld,ud,nh,uh,ns,us]
  exact Tree.good (P:=fun u => 0 ≤ poly field2 (u 2) (u 1) (u 3) (u 4) (u 0*(1-u 4)))
    (f:=fun B _ => berry20 B) (fun u B _ h => berry20_ok u B h) _ ok checked22
def berry30 (B : Block 5) : Bool :=
  let b := 164
  let a0 := IntWord.const 1
  let a1 := IntWord.aff b 15 (B 2).1 (B 2).2
  let a2 := a0.times (IntWord.const 0x186a0)
  let a3 := a2.bump b 15
  let a4 := a3.minus a1
  let a5 := a4.times a4
  let a6 := IntWord.const 79
  let a7 := a6.times a1
  let a8 := IntWord.aff b 1 (B 4).1 (B 4).2
  let a9 := a7.times a8
  let a10 := IntWord.const 47
  let a11 := a10.times a1
  let a12 := IntWord.aff b 75 (B 1).1 (B 1).2
  let a13 := a11.times a12
  let a14 := IntWord.aff b 5 (B 3).1 (B 3).2
  let a15 := a13.times a14
  let a16 := a9.times (IntWord.const 0xc350)
  let a17 := a16.bump b 75
  let a18 := a17.bump b 5
  let a19 := a15.bump b 1
  let a20 := a18.plus a19
  let a21 := a7.times a1
  let a22 := IntWord.const 17
  let a23 := a22.times (IntWord.const 0x2710)
  let a24 := a23.bump b 75
  let a25 := a24.plus a12
  let a26 := a21.times a25
  let a27 := a26.times a14
  let a28 := a20.times (IntWord.const 0x30d40)
  let a29 := a28.bump b 15
  let a30 := a27.bump b 1
  let a31 := a29.plus a30
  let a32 := IntWord.const 21
  let a33 := a2.bump b 1
  let a34 := a33.minus a8
  let a35 := a32.times a34
  let a36 := IntWord.aff b 150 (B 0).1 (B 0).2
  let a37 := a36.times a34
  let a38 := a35.times a37
  let a39 := a38.times a37
  let a40 := a31.times (IntWord.const 0x7d0)
  let a41 := a40.bump b 150
  let a42 := a41.bump b 150
  let a43 := a42.bump b 1
  let a44 := a43.bump b 1
  let a45 := a39.bump b 75
  let a46 := a45.bump b 15
  let a47 := a46.bump b 15
  let a48 := a47.bump b 5
  let a49 := a44.plus a48
  let a50 := IntWord.const 63
  let a51 := a50.times (IntWord.const 0x13880)
  let a52 := a51.bump b 15
  let a53 := a7.plus a52
  let a54 := IntWord.const 0x62d
  let a55 := IntWord.const 1
  let a56 := a55.times (IntWord.const 0xc350)
  let a57 := a56.bump b 1
  let a58 := a8.minus a57
  let a59 := a54.times a58
  let a60 := a53.times (IntWord.const 10)
  let a61 := a60.bump b 1
  let a62 := a59.bump b 15
  let a63 := a61.plus a62
  let a64 := IntWord.const 141
  let a65 := a58.times a58
  let a66 := a65.times a58
  let a67 := a64.times a66
  let a68 := a63.times (IntWord.const 0x5f5e100)
  let a69 := a68.bump b 1
  let a70 := a69.bump b 1
  let a71 := a67.bump b 15
  let a72 := a70.plus a71
  let a73 := a37.times a72
  let a74 := a49.times (IntWord.const 5)
  let a75 := a74.bump b 1
  let a76 := a73.bump b 150
  let a77 := a76.bump b 75
  let a78 := a77.bump b 15
  let a79 := a78.bump b 5
  let a80 := a75.minus a79
  let a81 := a5.times a80
  let a82 := IntWord.const 17
  let a83 := a82.times a4
  let a84 := a83.times a1
  let a85 := a84.times a1
  let a86 := a14.times a14
  let a87 := a14.times (IntWord.const 0x186a0)
  let a88 := a87.bump b 5
  let a89 := a86.minus a88
  let a90 := a85.times a89
  let a91 := a81.bump b 5
  let a92 := a90.times (IntWord.const 0x12a05f200)
  let a93 := a92.bump b 150
  let a94 := a93.bump b 150
  let a95 := a94.bump b 75
  let a96 := a95.bump b 15
  let a97 := a96.bump b 1
  let a98 := a97.bump b 1
  let a99 := a98.bump b 1
  let a100 := a99.bump b 1
  let a101 := a91.plus a100
  let a102 := a1.times a14
  let a103 := a4.times (IntWord.const 0x186a0)
  let a104 := a103.bump b 5
  let a105 := a104.minus a102
  let a106 := a105.times a105
  let a107 := a37.times a106
  let a108 := a107.times (IntWord.const 0xf4240)
  let a109 := a108.bump b 150
  let a110 := a109.bump b 75
  let a111 := a110.bump b 15
  let a112 := a111.bump b 15
  let a113 := a112.bump b 1
  let a114 := a113.bump b 1
  let a115 := a114.bump b 1
  let a116 := a101.minus a115
  IntWord.pass b 450 a116
lemma berry30_ok : Proves 5 0x186a0 berry30 (fun u => 0 ≤ (1-u 2)*(1-u 2)*(0.79*u 2*u 4+0.94*u 2*u 1*u 3+0.79*u 2*u 2*(1.7+u 1)*u 3+10.5*(1-u 4)*(u 0*(1-u 4))*(u 0*(1-u 4))-u 0*(1-u 4)*(0.79*u 2+0.504+1.581*(u 4-0.5)+14.1*((u 4-0.5)*(u 4-0.5)*(u 4-0.5))))+0.85*(1-u 2)*u 2*u 2*(u 3*u 3-u 3)-u 0*(1-u 4)*((1-u 2-u 2*u 3)*(1-u 2-u 2*u 3))) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![150,75,15,5,1]
  let b := 164
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := hr 2
  have p2 := p0.scale 0x186a0
  have p3 := p2.lift 2
  have p4 := p3.sub p1 (by decide +kernel)
  have p5 := p4.mul p4
  have p6 := QR.atom (x:=t) (s:=s) (b:=b) 79 100 0.79 (by norm_num)
  have p7 := p6.mul p1
  have p8 := hr 4
  have p9 := p7.mul p8
  have p10 := QR.atom (x:=t) (s:=s) (b:=b) 47 50 0.94 (by norm_num)
  have p11 := p10.mul p1
  have p12 := hr 1
  have p13 := p11.mul p12
  have p14 := hr 3
  have p15 := p13.mul p14
  have p16 := p9.scale 0xc350
  have p17 := p16.lift 1
  have p18 := p17.lift 3
  have p19 := p15.lift 4
  have p20 := p18.add p19 (by decide +kernel)
  have p21 := p7.mul p1
  have p22 := QR.atom (x:=t) (s:=s) (b:=b) 17 10 1.7 (by norm_num)
  have p23 := p22.scale 0x2710
  have p24 := p23.lift 1
  have p25 := p24.add p12 (by decide +kernel)
  have p26 := p21.mul p25
  have p27 := p26.mul p14
  have p28 := p20.scale 0x30d40
  have p29 := p28.lift 2
  have p30 := p27.lift 4
  have p31 := p29.add p30 (by decide +kernel)
  have p32 := QR.atom (x:=t) (s:=s) (b:=b) 21 2 10.5 (by norm_num)
  have p33 := p2.lift 4
  have p34 := p33.sub p8 (by decide +kernel)
  have p35 := p32.mul p34
  have p36 := hr 0
  have p37 := p36.mul p34
  have p38 := p35.mul p37
  have p39 := p38.mul p37
  have p40 := p31.scale 0x7d0
  have p41 := p40.lift 0
  have p42 := p41.lift 0
  have p43 := p42.lift 4
  have p44 := p43.lift 4
  have p45 := p39.lift 1
  have p46 := p45.lift 2
  have p47 := p46.lift 2
  have p48 := p47.lift 3
  have p49 := p44.add p48 (by decide +kernel)
  have p50 := QR.atom (x:=t) (s:=s) (b:=b) 63 125 0.504 (by norm_num)
  have p51 := p50.scale 0x13880
  have p52 := p51.lift 2
  have p53 := p7.add p52 (by decide +kernel)
  have p54 := QR.atom (x:=t) (s:=s) (b:=b) 0x62d 1000 1.581 (by norm_num)
  have p55 := QR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p56 := p55.scale 0xc350
  have p57 := p56.lift 4
  have p58 := p8.sub p57 (by decide +kernel)
  have p59 := p54.mul p58
  have p60 := p53.scale 10
  have p61 := p60.lift 4
  have p62 := p59.lift 2
  have p63 := p61.add p62 (by decide +kernel)
  have p64 := QR.atom (x:=t) (s:=s) (b:=b) 141 10 14.1 (by norm_num)
  have p65 := p58.mul p58
  have p66 := p65.mul p58
  have p67 := p64.mul p66
  have p68 := p63.scale 0x5f5e100
  have p69 := p68.lift 4
  have p70 := p69.lift 4
  have p71 := p67.lift 2
  have p72 := p70.add p71 (by decide +kernel)
  have p73 := p37.mul p72
  have p74 := p49.scale 5
  have p75 := p74.lift 4
  have p76 := p73.lift 0
  have p77 := p76.lift 1
  have p78 := p77.lift 2
  have p79 := p78.lift 3
  have p80 := p75.sub p79 (by decide +kernel)
  have p81 := p5.mul p80
  have p82 := QR.atom (x:=t) (s:=s) (b:=b) 17 20 0.85 (by norm_num)
  have p83 := p82.mul p4
  have p84 := p83.mul p1
  have p85 := p84.mul p1
  have p86 := p14.mul p14
  have p87 := p14.scale 0x186a0
  have p88 := p87.lift 3
  have p89 := p86.sub p88 (by decide +kernel)
  have p90 := p85.mul p89
  have p91 := p81.lift 3
  have p92 := p90.scale 0x12a05f200
  have p93 := p92.lift 0
  have p94 := p93.lift 0
  have p95 := p94.lift 1
  have p96 := p95.lift 2
  have p97 := p96.lift 4
  have p98 := p97.lift 4
  have p99 := p98.lift 4
  have p100 := p99.lift 4
  have p101 := p91.add p100 (by decide +kernel)
  have p102 := p1.mul p14
  have p103 := p4.scale 0x186a0
  have p104 := p103.lift 3
  have p105 := p104.sub p102 (by decide +kernel)
  have p106 := p105.mul p105
  have p107 := p37.mul p106
  have p108 := p107.scale 0xf4240
  have p109 := p108.lift 0
  have p110 := p109.lift 1
  have p111 := p110.lift 2
  have p112 := p111.lift 2
  have p113 := p112.lift 4
  have p114 := p113.lift 4
  have p115 := p114.lift 4
  have p116 := p101.sub p115 (by decide +kernel)
  refine p116.yes (m:=450) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=150) rfl ?_
  refine Grid.next (n:=75) rfl ?_
  refine Grid.next (n:=15) rfl ?_
  refine Grid.next (n:=5) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _
def berry31 (B : Block 5) : Bool :=
  let b := 89
  let a0 := IntWord.const 1
  let a1 := IntWord.aff b 4 (B 2).1 (B 2).2
  let a2 := a0.times (IntWord.const 0x186a0)
  let a3 := a2.bump b 4
  let a4 := a3.minus a1
  let a5 := IntWord.aff b 1 (B 4).1 (B 4).2
  let a6 := IntWord.aff b 2 (B 3).1 (B 3).2
  let a7 := a2.bump b 2
  let a8 := a7.plus a6
  let a9 := a1.times a8
  let a10 := a5.times (IntWord.const 0x186a0)
  let a11 := a10.bump b 4
  let a12 := a11.bump b 2
  let a13 := a9.bump b 1
  let a14 := a12.minus a13
  let a15 := a4.times a14
  let a16 := IntWord.aff b 12 (B 1).1 (B 1).2
  let a17 := a1.times a16
  let a18 := a15.bump b 12
  let a19 := a17.times (IntWord.const 0x186a0)
  let a20 := a19.bump b 4
  let a21 := a20.bump b 2
  let a22 := a21.bump b 1
  let a23 := a18.minus a22
  let a24 := IntWord.const 2
  let a25 := a24.times a1
  let a26 := a3.minus a25
  let a27 := a1.times a26
  let a28 := a27.times a16
  let a29 := a28.times a8
  let a30 := a23.times (IntWord.const 0x186a0)
  let a31 := a29.bump b 1
  let a32 := a30.minus a31
  IntWord.pass b 24 a32
lemma berry31_ok : Proves 5 0x186a0 berry31 (fun u => 0 ≤ (1-u 2)*(u 4-u 2*(1+u 3))-u 2*u 1-u 2*(1-2*u 2)*u 1*(1+u 3)) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![24,12,4,2,1]
  let b := 89
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := hr 2
  have p2 := p0.scale 0x186a0
  have p3 := p2.lift 2
  have p4 := p3.sub p1 (by decide +kernel)
  have p5 := hr 4
  have p6 := hr 3
  have p7 := p2.lift 3
  have p8 := p7.add p6 (by decide +kernel)
  have p9 := p1.mul p8
  have p10 := p5.scale 0x186a0
  have p11 := p10.lift 2
  have p12 := p11.lift 3
  have p13 := p9.lift 4
  have p14 := p12.sub p13 (by decide +kernel)
  have p15 := p4.mul p14
  have p16 := hr 1
  have p17 := p1.mul p16
  have p18 := p15.lift 1
  have p19 := p17.scale 0x186a0
  have p20 := p19.lift 2
  have p21 := p20.lift 3
  have p22 := p21.lift 4
  have p23 := p18.sub p22 (by decide +kernel)
  have p24 := QR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p25 := p24.mul p1
  have p26 := p3.sub p25 (by decide +kernel)
  have p27 := p1.mul p26
  have p28 := p27.mul p16
  have p29 := p28.mul p8
  have p30 := p23.scale 0x186a0
  have p31 := p29.lift 4
  have p32 := p30.sub p31 (by decide +kernel)
  refine p32.yes (m:=24) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=24) rfl ?_
  refine Grid.next (n:=12) rfl ?_
  refine Grid.next (n:=4) rfl ?_
  refine Grid.next (n:=2) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _
def berry32 (B : Block 5) : Bool :=
  let b := 238
  let a0 := IntWord.const 1
  let a1 := IntWord.const 2
  let a2 := IntWord.aff b 20 (B 2).1 (B 2).2
  let a3 := a1.times a2
  let a4 := a0.times (IntWord.const 0x186a0)
  let a5 := a4.bump b 20
  let a6 := a5.minus a3
  let a7 := a5.minus a2
  let a8 := a6.times a7
  let a9 := IntWord.const 67
  let a10 := IntWord.const 497
  let a11 := IntWord.aff b 140 (B 1).1 (B 1).2
  let a12 := a10.times a11
  let a13 := a9.times (IntWord.const 0x61a80)
  let a14 := a13.bump b 140
  let a15 := a14.minus a12
  let a16 := a2.times a15
  let a17 := IntWord.aff b 5 (B 3).1 (B 3).2
  let a18 := a16.times a17
  let a19 := a8.times (IntWord.const 0x2faf080)
  let a20 := a19.bump b 140
  let a21 := a20.bump b 5
  let a22 := a18.bump b 20
  let a23 := a21.plus a22
  let a24 := a7.times a7
  let a25 := IntWord.const 79
  let a26 := a25.times a2
  let a27 := IntWord.aff b 1 (B 4).1 (B 4).2
  let a28 := a26.times a27
  let a29 := IntWord.const 47
  let a30 := a29.times a2
  let a31 := a30.times a11
  let a32 := a31.times a17
  let a33 := a28.times (IntWord.const 0xc350)
  let a34 := a33.bump b 140
  let a35 := a34.bump b 5
  let a36 := a32.bump b 1
  let a37 := a35.plus a36
  let a38 := a26.times a2
  let a39 := IntWord.const 17
  let a40 := a39.times (IntWord.const 0x2710)
  let a41 := a40.bump b 140
  let a42 := a41.plus a11
  let a43 := a38.times a42
  let a44 := a43.times a17
  let a45 := a37.times (IntWord.const 0x30d40)
  let a46 := a45.bump b 20
  let a47 := a44.bump b 1
  let a48 := a46.plus a47
  let a49 := IntWord.const 21
  let a50 := a4.bump b 1
  let a51 := a50.minus a27
  let a52 := a49.times a51
  let a53 := IntWord.aff b 420 (B 0).1 (B 0).2
  let a54 := a53.times a51
  let a55 := a52.times a54
  let a56 := a55.times a54
  let a57 := a48.times (IntWord.const 0x7d0)
  let a58 := a57.bump b 420
  let a59 := a58.bump b 420
  let a60 := a59.bump b 1
  let a61 := a60.bump b 1
  let a62 := a56.bump b 140
  let a63 := a62.bump b 20
  let a64 := a63.bump b 20
  let a65 := a64.bump b 5
  let a66 := a61.plus a65
  let a67 := IntWord.const 63
  let a68 := a67.times (IntWord.const 0x13880)
  let a69 := a68.bump b 20
  let a70 := a26.plus a69
  let a71 := IntWord.const 0x62d
  let a72 := IntWord.const 1
  let a73 := a72.times (IntWord.const 0xc350)
  let a74 := a73.bump b 1
  let a75 := a27.minus a74
  let a76 := a71.times a75
  let a77 := a70.times (IntWord.const 10)
  let a78 := a77.bump b 1
  let a79 := a76.bump b 20
  let a80 := a78.plus a79
  let a81 := IntWord.const 141
  let a82 := a75.times a75
  let a83 := a82.times a75
  let a84 := a81.times a83
  let a85 := a80.times (IntWord.const 0x5f5e100)
  let a86 := a85.bump b 1
  let a87 := a86.bump b 1
  let a88 := a84.bump b 20
  let a89 := a87.plus a88
  let a90 := a54.times a89
  let a91 := a66.times (IntWord.const 5)
  let a92 := a91.bump b 1
  let a93 := a90.bump b 420
  let a94 := a93.bump b 140
  let a95 := a94.bump b 20
  let a96 := a95.bump b 5
  let a97 := a92.minus a96
  let a98 := a24.times a97
  let a99 := IntWord.const 17
  let a100 := a99.times a7
  let a101 := a100.times a2
  let a102 := a101.times a2
  let a103 := a17.times a17
  let a104 := a17.times (IntWord.const 0x186a0)
  let a105 := a104.bump b 5
  let a106 := a103.minus a105
  let a107 := a102.times a106
  let a108 := a98.bump b 5
  let a109 := a107.times (IntWord.const 0x12a05f200)
  let a110 := a109.bump b 420
  let a111 := a110.bump b 420
  let a112 := a111.bump b 140
  let a113 := a112.bump b 20
  let a114 := a113.bump b 1
  let a115 := a114.bump b 1
  let a116 := a115.bump b 1
  let a117 := a116.bump b 1
  let a118 := a108.plus a117
  let a119 := a2.times a17
  let a120 := a7.times (IntWord.const 0x186a0)
  let a121 := a120.bump b 5
  let a122 := a121.minus a119
  let a123 := a122.times a122
  let a124 := a54.times a123
  let a125 := a124.times (IntWord.const 0xf4240)
  let a126 := a125.bump b 420
  let a127 := a126.bump b 140
  let a128 := a127.bump b 20
  let a129 := a128.bump b 20
  let a130 := a129.bump b 1
  let a131 := a130.bump b 1
  let a132 := a131.bump b 1
  let a133 := a118.minus a132
  let a134 := a23.times a133
  let a135 := a10.times a6
  let a136 := a4.bump b 5
  let a137 := a136.plus a17
  let a138 := a2.times a137
  let a139 := a27.times (IntWord.const 0x186a0)
  let a140 := a139.bump b 20
  let a141 := a140.bump b 5
  let a142 := a138.bump b 1
  let a143 := a141.minus a142
  let a144 := a7.times a143
  let a145 := a2.times a11
  let a146 := a144.bump b 140
  let a147 := a145.times (IntWord.const 0x186a0)
  let a148 := a147.bump b 20
  let a149 := a148.bump b 5
  let a150 := a149.bump b 1
  let a151 := a146.minus a150
  let a152 := a2.times a6
  let a153 := a152.times a11
  let a154 := a153.times a137
  let a155 := a151.times (IntWord.const 0x186a0)
  let a156 := a154.bump b 1
  let a157 := a155.minus a156
  let a158 := a135.times a157
  let a159 := a158.times a157
  let a160 := a159.times (IntWord.const 0xf4240)
  let a161 := a160.bump b 420
  let a162 := a161.bump b 420
  let a163 := a162.bump b 20
  let a164 := a163.bump b 5
  let a165 := a164.bump b 1
  let a166 := a165.bump b 1
  let a167 := a134.plus a166
  IntWord.pass b 0x4ec a167
lemma berry32_ok : Proves 5 0x186a0 berry32 (fun u => 0 ≤ ((1-2*u 2)*(1-u 2)+u 2*(0.536-0.994*u 1)*u 3)*((1-u 2)*(1-u 2)*(0.79*u 2*u 4+0.94*u 2*u 1*u 3+0.79*u 2*u 2*(1.7+u 1)*u 3+10.5*(1-u 4)*(u 0*(1-u 4))*(u 0*(1-u 4))-u 0*(1-u 4)*(0.79*u 2+0.504+1.581*(u 4-0.5)+14.1*((u 4-0.5)*(u 4-0.5)*(u 4-0.5))))+0.85*(1-u 2)*u 2*u 2*(u 3*u 3-u 3)-u 0*(1-u 4)*((1-u 2-u 2*u 3)*(1-u 2-u 2*u 3)))+0.994*(1-2*u 2)*((1-u 2)*(u 4-u 2*(1+u 3))-u 2*u 1-u 2*(1-2*u 2)*u 1*(1+u 3))*((1-u 2)*(u 4-u 2*(1+u 3))-u 2*u 1-u 2*(1-2*u 2)*u 1*(1+u 3))) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![420,140,20,5,1]
  let b := 238
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := QR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p2 := hr 2
  have p3 := p1.mul p2
  have p4 := p0.scale 0x186a0
  have p5 := p4.lift 2
  have p6 := p5.sub p3 (by decide +kernel)
  have p7 := p5.sub p2 (by decide +kernel)
  have p8 := p6.mul p7
  have p9 := QR.atom (x:=t) (s:=s) (b:=b) 67 125 0.536 (by norm_num)
  have p10 := QR.atom (x:=t) (s:=s) (b:=b) 497 500 0.994 (by norm_num)
  have p11 := hr 1
  have p12 := p10.mul p11
  have p13 := p9.scale 0x61a80
  have p14 := p13.lift 1
  have p15 := p14.sub p12 (by decide +kernel)
  have p16 := p2.mul p15
  have p17 := hr 3
  have p18 := p16.mul p17
  have p19 := p8.scale 0x2faf080
  have p20 := p19.lift 1
  have p21 := p20.lift 3
  have p22 := p18.lift 2
  have p23 := p21.add p22 (by decide +kernel)
  have p24 := p7.mul p7
  have p25 := QR.atom (x:=t) (s:=s) (b:=b) 79 100 0.79 (by norm_num)
  have p26 := p25.mul p2
  have p27 := hr 4
  have p28 := p26.mul p27
  have p29 := QR.atom (x:=t) (s:=s) (b:=b) 47 50 0.94 (by norm_num)
  have p30 := p29.mul p2
  have p31 := p30.mul p11
  have p32 := p31.mul p17
  have p33 := p28.scale 0xc350
  have p34 := p33.lift 1
  have p35 := p34.lift 3
  have p36 := p32.lift 4
  have p37 := p35.add p36 (by decide +kernel)
  have p38 := p26.mul p2
  have p39 := QR.atom (x:=t) (s:=s) (b:=b) 17 10 1.7 (by norm_num)
  have p40 := p39.scale 0x2710
  have p41 := p40.lift 1
  have p42 := p41.add p11 (by decide +kernel)
  have p43 := p38.mul p42
  have p44 := p43.mul p17
  have p45 := p37.scale 0x30d40
  have p46 := p45.lift 2
  have p47 := p44.lift 4
  have p48 := p46.add p47 (by decide +kernel)
  have p49 := QR.atom (x:=t) (s:=s) (b:=b) 21 2 10.5 (by norm_num)
  have p50 := p4.lift 4
  have p51 := p50.sub p27 (by decide +kernel)
  have p52 := p49.mul p51
  have p53 := hr 0
  have p54 := p53.mul p51
  have p55 := p52.mul p54
  have p56 := p55.mul p54
  have p57 := p48.scale 0x7d0
  have p58 := p57.lift 0
  have p59 := p58.lift 0
  have p60 := p59.lift 4
  have p61 := p60.lift 4
  have p62 := p56.lift 1
  have p63 := p62.lift 2
  have p64 := p63.lift 2
  have p65 := p64.lift 3
  have p66 := p61.add p65 (by decide +kernel)
  have p67 := QR.atom (x:=t) (s:=s) (b:=b) 63 125 0.504 (by norm_num)
  have p68 := p67.scale 0x13880
  have p69 := p68.lift 2
  have p70 := p26.add p69 (by decide +kernel)
  have p71 := QR.atom (x:=t) (s:=s) (b:=b) 0x62d 1000 1.581 (by norm_num)
  have p72 := QR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p73 := p72.scale 0xc350
  have p74 := p73.lift 4
  have p75 := p27.sub p74 (by decide +kernel)
  have p76 := p71.mul p75
  have p77 := p70.scale 10
  have p78 := p77.lift 4
  have p79 := p76.lift 2
  have p80 := p78.add p79 (by decide +kernel)
  have p81 := QR.atom (x:=t) (s:=s) (b:=b) 141 10 14.1 (by norm_num)
  have p82 := p75.mul p75
  have p83 := p82.mul p75
  have p84 := p81.mul p83
  have p85 := p80.scale 0x5f5e100
  have p86 := p85.lift 4
  have p87 := p86.lift 4
  have p88 := p84.lift 2
  have p89 := p87.add p88 (by decide +kernel)
  have p90 := p54.mul p89
  have p91 := p66.scale 5
  have p92 := p91.lift 4
  have p93 := p90.lift 0
  have p94 := p93.lift 1
  have p95 := p94.lift 2
  have p96 := p95.lift 3
  have p97 := p92.sub p96 (by decide +kernel)
  have p98 := p24.mul p97
  have p99 := QR.atom (x:=t) (s:=s) (b:=b) 17 20 0.85 (by norm_num)
  have p100 := p99.mul p7
  have p101 := p100.mul p2
  have p102 := p101.mul p2
  have p103 := p17.mul p17
  have p104 := p17.scale 0x186a0
  have p105 := p104.lift 3
  have p106 := p103.sub p105 (by decide +kernel)
  have p107 := p102.mul p106
  have p108 := p98.lift 3
  have p109 := p107.scale 0x12a05f200
  have p110 := p109.lift 0
  have p111 := p110.lift 0
  have p112 := p111.lift 1
  have p113 := p112.lift 2
  have p114 := p113.lift 4
  have p115 := p114.lift 4
  have p116 := p115.lift 4
  have p117 := p116.lift 4
  have p118 := p108.add p117 (by decide +kernel)
  have p119 := p2.mul p17
  have p120 := p7.scale 0x186a0
  have p121 := p120.lift 3
  have p122 := p121.sub p119 (by decide +kernel)
  have p123 := p122.mul p122
  have p124 := p54.mul p123
  have p125 := p124.scale 0xf4240
  have p126 := p125.lift 0
  have p127 := p126.lift 1
  have p128 := p127.lift 2
  have p129 := p128.lift 2
  have p130 := p129.lift 4
  have p131 := p130.lift 4
  have p132 := p131.lift 4
  have p133 := p118.sub p132 (by decide +kernel)
  have p134 := p23.mul p133
  have p135 := p10.mul p6
  have p136 := p4.lift 3
  have p137 := p136.add p17 (by decide +kernel)
  have p138 := p2.mul p137
  have p139 := p27.scale 0x186a0
  have p140 := p139.lift 2
  have p141 := p140.lift 3
  have p142 := p138.lift 4
  have p143 := p141.sub p142 (by decide +kernel)
  have p144 := p7.mul p143
  have p145 := p2.mul p11
  have p146 := p144.lift 1
  have p147 := p145.scale 0x186a0
  have p148 := p147.lift 2
  have p149 := p148.lift 3
  have p150 := p149.lift 4
  have p151 := p146.sub p150 (by decide +kernel)
  have p152 := p2.mul p6
  have p153 := p152.mul p11
  have p154 := p153.mul p137
  have p155 := p151.scale 0x186a0
  have p156 := p154.lift 4
  have p157 := p155.sub p156 (by decide +kernel)
  have p158 := p135.mul p157
  have p159 := p158.mul p157
  have p160 := p159.scale 0xf4240
  have p161 := p160.lift 0
  have p162 := p161.lift 0
  have p163 := p162.lift 2
  have p164 := p163.lift 3
  have p165 := p164.lift 4
  have p166 := p165.lift 4
  have p167 := p134.add p166 (by decide +kernel)
  refine p167.yes (m:=0x4ec) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=420) rfl ?_
  refine Grid.next (n:=140) rfl ?_
  refine Grid.next (n:=20) rfl ?_
  refine Grid.next (n:=5) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _
def check3 (B : Block 5) (n : ℕ) :=
  if n=0 then berry30 B else berry31 B && berry32 B
lemma sound3 (u : Fin 5 → ℝ) (B : Block 5) (n : ℕ) (h : Inside 0x186a0 B u)
    (ok : check3 B n = true) : yes field3 (u 2) (u 1) (u 3) (u 4) (u 0*(1-u 4)) := by
  unfold check3 at ok
  split at ok
  · exact Or.inl (berry30_ok u B h ok)
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
  exact Or.inr ⟨berry31_ok u B h a,berry32_ok u B h b⟩
def tree30 : Tree 5 :=
  (Bits.readTree 12 0x21084000140186a0400d8030d404019c0493e1610840001400c350610840001400927c60000a0030d4200ce00f424a01300061a8201920124f8a025600c350202b80186a0308420000a003d082006c00493e30000500186a18420000a00186a2006c0030d4200ce00aae6b084000140030d4400d80061a84019c028de8a108000280061a8801b000c350803380249f2812880186a0c0030d4400740061a84000200493ea00ec0061a82000100186a500cf0030d45037d0061a8103a900c350103d50061a85058e00c3505)
lemma checked30 : tree30.run check3 ![(0,0x186a0),(0x7530,0xd1c4),(0x1518,0x16fb),(0,0),(0,0x186a0)] = true := by decide +kernel
def tree31 : Tree 5 :=
  (Bits.readTree 13 0x8400014028de8800c42bde7900174055731402383010b1000020249f0201ce1c3a908000100c3501000080927c2c2100005013d6258420000a095894900005039fbc40067013d625009805b8d848000280927c0809580aae62c00014030d4060000a0146f450000508de82400008086472c000141f47d10000201e848b08000281cfde2001b02dc6c24000141f47d10000201e848a00010061a8184000140186a0400d816e361003b4030d40409a00493e14108427ac41200c35030000504ac4a400008055732c000140e7ef120000a0958948000100aae65000080186a0c20000a0061a82006c073f78801da00c35030030d41800028051bd14000140a4cb920000a05265c800620061a830000500a37a2003102932e480002810673a400014028de8801880a4cb90023800c3504045c01e849408080e7ef10092c0186a0409dc0249f14112c16e36120030d42003a0061a820092073f78800ea00c350200010030d4500ce05b8d8400fa0061a8505ba09eb10405e600c3501061200c3505)
lemma checked31 : tree31.run check3 ![(0,0x186a0),(0x7530,0xd1c4),(0x1518,0x16fb),(0x186a0,0x124f80),(0,0x186a0)] = true := by decide +kernel
def tree32 : Tree 5 :=
  (Bits.readTree 1 0x100c3505)
lemma checked32 : tree32.run (fun B _ => berry30 B) ![(0,0x186a0),(0x7530,0xd1c4),(0x1518,0x16fb),(0x124f80,0x124f80),(0,0x186a0)] = true := by decide +kernel
theorem good3 : Good field3 := by
  refine ⟨by norm_num [field3],by norm_num [field3],by norm_num [field3],by norm_num [field3],
    by norm_num [field3],by norm_num [field3],?_⟩
  intro d h E s x ld ud nh uh ns us nx ux
  obtain ⟨t,⟨nt,ut⟩,ht⟩ := affine_unit (u:=0) (v:=1-s) (y:=x) ⟨nx,ux⟩
  rw [show x=t*(1-s) by linarith only [ht]]
  norm_num [field3] at ld ud nh uh
  constructor
  · intro e ue
    rcases e with rfl|e
    · have ok : Inside 0x186a0 ![(0,0x186a0),(0x7530,0xd1c4),(0x1518,0x16fb),(0,0),(0,0x186a0)] ![t,h,d,0,s] := by
        intro i;fin_cases i <;> norm_num <;> constructor <;> linarith only [nt,ut,ld,ud,nh,uh,ns,us]
      exact Tree.good (P:=fun u => yes field3 (u 2) (u 1) (u 3) (u 4) (u 0*(1-u 4)))
        sound3 _ ok checked30
    have ok : Inside 0x186a0 ![(0,0x186a0),(0x7530,0xd1c4),(0x1518,0x16fb),(0x186a0,0x124f80),(0,0x186a0)] ![t,h,d,E,s] := by
      intro i;fin_cases i <;> norm_num <;> constructor <;> linarith only [nt,ut,ld,ud,nh,uh,ns,us,e,ue]
    exact Tree.good (P:=fun u => yes field3 (u 2) (u 1) (u 3) (u 4) (u 0*(1-u 4)))
      sound3 _ ok checked31
  have ok : Inside 0x186a0 ![(0,0x186a0),(0x7530,0xd1c4),(0x1518,0x16fb),(0x124f80,0x124f80),(0,0x186a0)] ![t,h,d,12,s] := by
    intro i;fin_cases i <;> norm_num <;> constructor <;> linarith only [nt,ut,ld,ud,nh,uh,ns,us]
  exact Tree.good (P:=fun u => 0 ≤ poly field3 (u 2) (u 1) (u 3) (u 4) (u 0*(1-u 4)))
    (f:=fun B _ => berry30 B) (fun u B _ h => berry30_ok u B h) _ ok checked32
def berry40 (B : Block 5) : Bool :=
  let b := 168
  let a0 := IntWord.const 1
  let a1 := IntWord.aff b 15 (B 2).1 (B 2).2
  let a2 := a0.times (IntWord.const 0x186a0)
  let a3 := a2.bump b 15
  let a4 := a3.minus a1
  let a5 := a4.times a4
  let a6 := IntWord.const 79
  let a7 := a6.times a1
  let a8 := IntWord.aff b 1 (B 4).1 (B 4).2
  let a9 := a7.times a8
  let a10 := IntWord.const 47
  let a11 := a10.times a1
  let a12 := IntWord.aff b 75 (B 1).1 (B 1).2
  let a13 := a11.times a12
  let a14 := IntWord.aff b 5 (B 3).1 (B 3).2
  let a15 := a13.times a14
  let a16 := a9.times (IntWord.const 0xc350)
  let a17 := a16.bump b 75
  let a18 := a17.bump b 5
  let a19 := a15.bump b 1
  let a20 := a18.plus a19
  let a21 := a7.times a1
  let a22 := IntWord.const 17
  let a23 := a22.times (IntWord.const 0x2710)
  let a24 := a23.bump b 75
  let a25 := a24.plus a12
  let a26 := a21.times a25
  let a27 := a26.times a14
  let a28 := a20.times (IntWord.const 0x30d40)
  let a29 := a28.bump b 15
  let a30 := a27.bump b 1
  let a31 := a29.plus a30
  let a32 := IntWord.const 19
  let a33 := a2.bump b 1
  let a34 := a33.minus a8
  let a35 := a32.times a34
  let a36 := IntWord.aff b 150 (B 0).1 (B 0).2
  let a37 := a36.times a34
  let a38 := a35.times a37
  let a39 := a38.times a37
  let a40 := a31.times (IntWord.const 0x7d0)
  let a41 := a40.bump b 150
  let a42 := a41.bump b 150
  let a43 := a42.bump b 1
  let a44 := a43.bump b 1
  let a45 := a39.bump b 75
  let a46 := a45.bump b 15
  let a47 := a46.bump b 15
  let a48 := a47.bump b 5
  let a49 := a44.plus a48
  let a50 := IntWord.const 0x3ef
  let a51 := a50.times (IntWord.const 0x1388)
  let a52 := a51.bump b 15
  let a53 := a7.plus a52
  let a54 := IntWord.const 681
  let a55 := IntWord.const 1
  let a56 := a55.times (IntWord.const 0xc350)
  let a57 := a56.bump b 1
  let a58 := a8.minus a57
  let a59 := a54.times a58
  let a60 := a53.times (IntWord.const 5)
  let a61 := a60.bump b 1
  let a62 := a59.bump b 15
  let a63 := a61.plus a62
  let a64 := IntWord.const 0x61f
  let a65 := a58.times a58
  let a66 := a65.times a58
  let a67 := a64.times a66
  let a68 := a63.times (IntWord.const 0x77359400)
  let a69 := a68.bump b 1
  let a70 := a69.bump b 1
  let a71 := a67.bump b 15
  let a72 := a70.plus a71
  let a73 := a37.times a72
  let a74 := a49.times (IntWord.const 50)
  let a75 := a74.bump b 1
  let a76 := a73.bump b 150
  let a77 := a76.bump b 75
  let a78 := a77.bump b 15
  let a79 := a78.bump b 5
  let a80 := a75.minus a79
  let a81 := a5.times a80
  let a82 := IntWord.const 17
  let a83 := a82.times a4
  let a84 := a83.times a1
  let a85 := a84.times a1
  let a86 := a14.times a14
  let a87 := a14.times (IntWord.const 0x186a0)
  let a88 := a87.bump b 5
  let a89 := a86.minus a88
  let a90 := a85.times a89
  let a91 := a81.bump b 5
  let a92 := a90.times (IntWord.const 0xba43b7400)
  let a93 := a92.bump b 150
  let a94 := a93.bump b 150
  let a95 := a94.bump b 75
  let a96 := a95.bump b 15
  let a97 := a96.bump b 1
  let a98 := a97.bump b 1
  let a99 := a98.bump b 1
  let a100 := a99.bump b 1
  let a101 := a91.plus a100
  let a102 := a1.times a14
  let a103 := a4.times (IntWord.const 0x186a0)
  let a104 := a103.bump b 5
  let a105 := a104.minus a102
  let a106 := a105.times a105
  let a107 := a37.times a106
  let a108 := a107.times (IntWord.const 0x989680)
  let a109 := a108.bump b 150
  let a110 := a109.bump b 75
  let a111 := a110.bump b 15
  let a112 := a111.bump b 15
  let a113 := a112.bump b 1
  let a114 := a113.bump b 1
  let a115 := a114.bump b 1
  let a116 := a101.minus a115
  IntWord.pass b 450 a116
lemma berry40_ok : Proves 5 0x186a0 berry40 (fun u => 0 ≤ (1-u 2)*(1-u 2)*(0.79*u 2*u 4+0.94*u 2*u 1*u 3+0.79*u 2*u 2*(1.7+u 1)*u 3+9.5*(1-u 4)*(u 0*(1-u 4))*(u 0*(1-u 4))-u 0*(1-u 4)*(0.79*u 2+0.5035+1.362*(u 4-0.5)+15.67*((u 4-0.5)*(u 4-0.5)*(u 4-0.5))))+0.85*(1-u 2)*u 2*u 2*(u 3*u 3-u 3)-u 0*(1-u 4)*((1-u 2-u 2*u 3)*(1-u 2-u 2*u 3))) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![150,75,15,5,1]
  let b := 168
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := hr 2
  have p2 := p0.scale 0x186a0
  have p3 := p2.lift 2
  have p4 := p3.sub p1 (by decide +kernel)
  have p5 := p4.mul p4
  have p6 := QR.atom (x:=t) (s:=s) (b:=b) 79 100 0.79 (by norm_num)
  have p7 := p6.mul p1
  have p8 := hr 4
  have p9 := p7.mul p8
  have p10 := QR.atom (x:=t) (s:=s) (b:=b) 47 50 0.94 (by norm_num)
  have p11 := p10.mul p1
  have p12 := hr 1
  have p13 := p11.mul p12
  have p14 := hr 3
  have p15 := p13.mul p14
  have p16 := p9.scale 0xc350
  have p17 := p16.lift 1
  have p18 := p17.lift 3
  have p19 := p15.lift 4
  have p20 := p18.add p19 (by decide +kernel)
  have p21 := p7.mul p1
  have p22 := QR.atom (x:=t) (s:=s) (b:=b) 17 10 1.7 (by norm_num)
  have p23 := p22.scale 0x2710
  have p24 := p23.lift 1
  have p25 := p24.add p12 (by decide +kernel)
  have p26 := p21.mul p25
  have p27 := p26.mul p14
  have p28 := p20.scale 0x30d40
  have p29 := p28.lift 2
  have p30 := p27.lift 4
  have p31 := p29.add p30 (by decide +kernel)
  have p32 := QR.atom (x:=t) (s:=s) (b:=b) 19 2 9.5 (by norm_num)
  have p33 := p2.lift 4
  have p34 := p33.sub p8 (by decide +kernel)
  have p35 := p32.mul p34
  have p36 := hr 0
  have p37 := p36.mul p34
  have p38 := p35.mul p37
  have p39 := p38.mul p37
  have p40 := p31.scale 0x7d0
  have p41 := p40.lift 0
  have p42 := p41.lift 0
  have p43 := p42.lift 4
  have p44 := p43.lift 4
  have p45 := p39.lift 1
  have p46 := p45.lift 2
  have p47 := p46.lift 2
  have p48 := p47.lift 3
  have p49 := p44.add p48 (by decide +kernel)
  have p50 := QR.atom (x:=t) (s:=s) (b:=b) 0x3ef 0x7d0 0.5035 (by norm_num)
  have p51 := p50.scale 0x1388
  have p52 := p51.lift 2
  have p53 := p7.add p52 (by decide +kernel)
  have p54 := QR.atom (x:=t) (s:=s) (b:=b) 681 500 1.362 (by norm_num)
  have p55 := QR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p56 := p55.scale 0xc350
  have p57 := p56.lift 4
  have p58 := p8.sub p57 (by decide +kernel)
  have p59 := p54.mul p58
  have p60 := p53.scale 5
  have p61 := p60.lift 4
  have p62 := p59.lift 2
  have p63 := p61.add p62 (by decide +kernel)
  have p64 := QR.atom (x:=t) (s:=s) (b:=b) 0x61f 100 15.67 (by norm_num)
  have p65 := p58.mul p58
  have p66 := p65.mul p58
  have p67 := p64.mul p66
  have p68 := p63.scale 0x77359400
  have p69 := p68.lift 4
  have p70 := p69.lift 4
  have p71 := p67.lift 2
  have p72 := p70.add p71 (by decide +kernel)
  have p73 := p37.mul p72
  have p74 := p49.scale 50
  have p75 := p74.lift 4
  have p76 := p73.lift 0
  have p77 := p76.lift 1
  have p78 := p77.lift 2
  have p79 := p78.lift 3
  have p80 := p75.sub p79 (by decide +kernel)
  have p81 := p5.mul p80
  have p82 := QR.atom (x:=t) (s:=s) (b:=b) 17 20 0.85 (by norm_num)
  have p83 := p82.mul p4
  have p84 := p83.mul p1
  have p85 := p84.mul p1
  have p86 := p14.mul p14
  have p87 := p14.scale 0x186a0
  have p88 := p87.lift 3
  have p89 := p86.sub p88 (by decide +kernel)
  have p90 := p85.mul p89
  have p91 := p81.lift 3
  have p92 := p90.scale 0xba43b7400
  have p93 := p92.lift 0
  have p94 := p93.lift 0
  have p95 := p94.lift 1
  have p96 := p95.lift 2
  have p97 := p96.lift 4
  have p98 := p97.lift 4
  have p99 := p98.lift 4
  have p100 := p99.lift 4
  have p101 := p91.add p100 (by decide +kernel)
  have p102 := p1.mul p14
  have p103 := p4.scale 0x186a0
  have p104 := p103.lift 3
  have p105 := p104.sub p102 (by decide +kernel)
  have p106 := p105.mul p105
  have p107 := p37.mul p106
  have p108 := p107.scale 0x989680
  have p109 := p108.lift 0
  have p110 := p109.lift 1
  have p111 := p110.lift 2
  have p112 := p111.lift 2
  have p113 := p112.lift 4
  have p114 := p113.lift 4
  have p115 := p114.lift 4
  have p116 := p101.sub p115 (by decide +kernel)
  refine p116.yes (m:=450) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=150) rfl ?_
  refine Grid.next (n:=75) rfl ?_
  refine Grid.next (n:=15) rfl ?_
  refine Grid.next (n:=5) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _
def berry41 (B : Block 5) : Bool :=
  let b := 89
  let a0 := IntWord.const 1
  let a1 := IntWord.aff b 4 (B 2).1 (B 2).2
  let a2 := a0.times (IntWord.const 0x186a0)
  let a3 := a2.bump b 4
  let a4 := a3.minus a1
  let a5 := IntWord.aff b 1 (B 4).1 (B 4).2
  let a6 := IntWord.aff b 2 (B 3).1 (B 3).2
  let a7 := a2.bump b 2
  let a8 := a7.plus a6
  let a9 := a1.times a8
  let a10 := a5.times (IntWord.const 0x186a0)
  let a11 := a10.bump b 4
  let a12 := a11.bump b 2
  let a13 := a9.bump b 1
  let a14 := a12.minus a13
  let a15 := a4.times a14
  let a16 := IntWord.aff b 12 (B 1).1 (B 1).2
  let a17 := a1.times a16
  let a18 := a15.bump b 12
  let a19 := a17.times (IntWord.const 0x186a0)
  let a20 := a19.bump b 4
  let a21 := a20.bump b 2
  let a22 := a21.bump b 1
  let a23 := a18.minus a22
  let a24 := IntWord.const 2
  let a25 := a24.times a1
  let a26 := a3.minus a25
  let a27 := a1.times a26
  let a28 := a27.times a16
  let a29 := a28.times a8
  let a30 := a23.times (IntWord.const 0x186a0)
  let a31 := a29.bump b 1
  let a32 := a30.minus a31
  IntWord.pass b 24 a32
lemma berry41_ok : Proves 5 0x186a0 berry41 (fun u => 0 ≤ (1-u 2)*(u 4-u 2*(1+u 3))-u 2*u 1-u 2*(1-2*u 2)*u 1*(1+u 3)) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![24,12,4,2,1]
  let b := 89
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := hr 2
  have p2 := p0.scale 0x186a0
  have p3 := p2.lift 2
  have p4 := p3.sub p1 (by decide +kernel)
  have p5 := hr 4
  have p6 := hr 3
  have p7 := p2.lift 3
  have p8 := p7.add p6 (by decide +kernel)
  have p9 := p1.mul p8
  have p10 := p5.scale 0x186a0
  have p11 := p10.lift 2
  have p12 := p11.lift 3
  have p13 := p9.lift 4
  have p14 := p12.sub p13 (by decide +kernel)
  have p15 := p4.mul p14
  have p16 := hr 1
  have p17 := p1.mul p16
  have p18 := p15.lift 1
  have p19 := p17.scale 0x186a0
  have p20 := p19.lift 2
  have p21 := p20.lift 3
  have p22 := p21.lift 4
  have p23 := p18.sub p22 (by decide +kernel)
  have p24 := QR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p25 := p24.mul p1
  have p26 := p3.sub p25 (by decide +kernel)
  have p27 := p1.mul p26
  have p28 := p27.mul p16
  have p29 := p28.mul p8
  have p30 := p23.scale 0x186a0
  have p31 := p29.lift 4
  have p32 := p30.sub p31 (by decide +kernel)
  refine p32.yes (m:=24) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=24) rfl ?_
  refine Grid.next (n:=12) rfl ?_
  refine Grid.next (n:=4) rfl ?_
  refine Grid.next (n:=2) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _
def berry42 (B : Block 5) : Bool :=
  let b := 242
  let a0 := IntWord.const 1
  let a1 := IntWord.const 2
  let a2 := IntWord.aff b 20 (B 2).1 (B 2).2
  let a3 := a1.times a2
  let a4 := a0.times (IntWord.const 0x186a0)
  let a5 := a4.bump b 20
  let a6 := a5.minus a3
  let a7 := a5.minus a2
  let a8 := a6.times a7
  let a9 := IntWord.const 51
  let a10 := IntWord.const 497
  let a11 := IntWord.aff b 140 (B 1).1 (B 1).2
  let a12 := a10.times a11
  let a13 := a9.times (IntWord.const 0x7a120)
  let a14 := a13.bump b 140
  let a15 := a14.minus a12
  let a16 := a2.times a15
  let a17 := IntWord.aff b 5 (B 3).1 (B 3).2
  let a18 := a16.times a17
  let a19 := a8.times (IntWord.const 0x2faf080)
  let a20 := a19.bump b 140
  let a21 := a20.bump b 5
  let a22 := a18.bump b 20
  let a23 := a21.plus a22
  let a24 := a7.times a7
  let a25 := IntWord.const 79
  let a26 := a25.times a2
  let a27 := IntWord.aff b 1 (B 4).1 (B 4).2
  let a28 := a26.times a27
  let a29 := IntWord.const 47
  let a30 := a29.times a2
  let a31 := a30.times a11
  let a32 := a31.times a17
  let a33 := a28.times (IntWord.const 0xc350)
  let a34 := a33.bump b 140
  let a35 := a34.bump b 5
  let a36 := a32.bump b 1
  let a37 := a35.plus a36
  let a38 := a26.times a2
  let a39 := IntWord.const 17
  let a40 := a39.times (IntWord.const 0x2710)
  let a41 := a40.bump b 140
  let a42 := a41.plus a11
  let a43 := a38.times a42
  let a44 := a43.times a17
  let a45 := a37.times (IntWord.const 0x30d40)
  let a46 := a45.bump b 20
  let a47 := a44.bump b 1
  let a48 := a46.plus a47
  let a49 := IntWord.const 19
  let a50 := a4.bump b 1
  let a51 := a50.minus a27
  let a52 := a49.times a51
  let a53 := IntWord.aff b 420 (B 0).1 (B 0).2
  let a54 := a53.times a51
  let a55 := a52.times a54
  let a56 := a55.times a54
  let a57 := a48.times (IntWord.const 0x7d0)
  let a58 := a57.bump b 420
  let a59 := a58.bump b 420
  let a60 := a59.bump b 1
  let a61 := a60.bump b 1
  let a62 := a56.bump b 140
  let a63 := a62.bump b 20
  let a64 := a63.bump b 20
  let a65 := a64.bump b 5
  let a66 := a61.plus a65
  let a67 := IntWord.const 0x3ef
  let a68 := a67.times (IntWord.const 0x1388)
  let a69 := a68.bump b 20
  let a70 := a26.plus a69
  let a71 := IntWord.const 681
  let a72 := IntWord.const 1
  let a73 := a72.times (IntWord.const 0xc350)
  let a74 := a73.bump b 1
  let a75 := a27.minus a74
  let a76 := a71.times a75
  let a77 := a70.times (IntWord.const 5)
  let a78 := a77.bump b 1
  let a79 := a76.bump b 20
  let a80 := a78.plus a79
  let a81 := IntWord.const 0x61f
  let a82 := a75.times a75
  let a83 := a82.times a75
  let a84 := a81.times a83
  let a85 := a80.times (IntWord.const 0x77359400)
  let a86 := a85.bump b 1
  let a87 := a86.bump b 1
  let a88 := a84.bump b 20
  let a89 := a87.plus a88
  let a90 := a54.times a89
  let a91 := a66.times (IntWord.const 50)
  let a92 := a91.bump b 1
  let a93 := a90.bump b 420
  let a94 := a93.bump b 140
  let a95 := a94.bump b 20
  let a96 := a95.bump b 5
  let a97 := a92.minus a96
  let a98 := a24.times a97
  let a99 := IntWord.const 17
  let a100 := a99.times a7
  let a101 := a100.times a2
  let a102 := a101.times a2
  let a103 := a17.times a17
  let a104 := a17.times (IntWord.const 0x186a0)
  let a105 := a104.bump b 5
  let a106 := a103.minus a105
  let a107 := a102.times a106
  let a108 := a98.bump b 5
  let a109 := a107.times (IntWord.const 0xba43b7400)
  let a110 := a109.bump b 420
  let a111 := a110.bump b 420
  let a112 := a111.bump b 140
  let a113 := a112.bump b 20
  let a114 := a113.bump b 1
  let a115 := a114.bump b 1
  let a116 := a115.bump b 1
  let a117 := a116.bump b 1
  let a118 := a108.plus a117
  let a119 := a2.times a17
  let a120 := a7.times (IntWord.const 0x186a0)
  let a121 := a120.bump b 5
  let a122 := a121.minus a119
  let a123 := a122.times a122
  let a124 := a54.times a123
  let a125 := a124.times (IntWord.const 0x989680)
  let a126 := a125.bump b 420
  let a127 := a126.bump b 140
  let a128 := a127.bump b 20
  let a129 := a128.bump b 20
  let a130 := a129.bump b 1
  let a131 := a130.bump b 1
  let a132 := a131.bump b 1
  let a133 := a118.minus a132
  let a134 := a23.times a133
  let a135 := a10.times a6
  let a136 := a4.bump b 5
  let a137 := a136.plus a17
  let a138 := a2.times a137
  let a139 := a27.times (IntWord.const 0x186a0)
  let a140 := a139.bump b 20
  let a141 := a140.bump b 5
  let a142 := a138.bump b 1
  let a143 := a141.minus a142
  let a144 := a7.times a143
  let a145 := a2.times a11
  let a146 := a144.bump b 140
  let a147 := a145.times (IntWord.const 0x186a0)
  let a148 := a147.bump b 20
  let a149 := a148.bump b 5
  let a150 := a149.bump b 1
  let a151 := a146.minus a150
  let a152 := a2.times a6
  let a153 := a152.times a11
  let a154 := a153.times a137
  let a155 := a151.times (IntWord.const 0x186a0)
  let a156 := a154.bump b 1
  let a157 := a155.minus a156
  let a158 := a135.times a157
  let a159 := a158.times a157
  let a160 := a159.times (IntWord.const 0x989680)
  let a161 := a160.bump b 420
  let a162 := a161.bump b 420
  let a163 := a162.bump b 20
  let a164 := a163.bump b 5
  let a165 := a164.bump b 1
  let a166 := a165.bump b 1
  let a167 := a134.plus a166
  IntWord.pass b 0x4ec a167
lemma berry42_ok : Proves 5 0x186a0 berry42 (fun u => 0 ≤ ((1-2*u 2)*(1-u 2)+u 2*(0.51-0.994*u 1)*u 3)*((1-u 2)*(1-u 2)*(0.79*u 2*u 4+0.94*u 2*u 1*u 3+0.79*u 2*u 2*(1.7+u 1)*u 3+9.5*(1-u 4)*(u 0*(1-u 4))*(u 0*(1-u 4))-u 0*(1-u 4)*(0.79*u 2+0.5035+1.362*(u 4-0.5)+15.67*((u 4-0.5)*(u 4-0.5)*(u 4-0.5))))+0.85*(1-u 2)*u 2*u 2*(u 3*u 3-u 3)-u 0*(1-u 4)*((1-u 2-u 2*u 3)*(1-u 2-u 2*u 3)))+0.994*(1-2*u 2)*((1-u 2)*(u 4-u 2*(1+u 3))-u 2*u 1-u 2*(1-2*u 2)*u 1*(1+u 3))*((1-u 2)*(u 4-u 2*(1+u 3))-u 2*u 1-u 2*(1-2*u 2)*u 1*(1+u 3))) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![420,140,20,5,1]
  let b := 242
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := QR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p2 := hr 2
  have p3 := p1.mul p2
  have p4 := p0.scale 0x186a0
  have p5 := p4.lift 2
  have p6 := p5.sub p3 (by decide +kernel)
  have p7 := p5.sub p2 (by decide +kernel)
  have p8 := p6.mul p7
  have p9 := QR.atom (x:=t) (s:=s) (b:=b) 51 100 0.51 (by norm_num)
  have p10 := QR.atom (x:=t) (s:=s) (b:=b) 497 500 0.994 (by norm_num)
  have p11 := hr 1
  have p12 := p10.mul p11
  have p13 := p9.scale 0x7a120
  have p14 := p13.lift 1
  have p15 := p14.sub p12 (by decide +kernel)
  have p16 := p2.mul p15
  have p17 := hr 3
  have p18 := p16.mul p17
  have p19 := p8.scale 0x2faf080
  have p20 := p19.lift 1
  have p21 := p20.lift 3
  have p22 := p18.lift 2
  have p23 := p21.add p22 (by decide +kernel)
  have p24 := p7.mul p7
  have p25 := QR.atom (x:=t) (s:=s) (b:=b) 79 100 0.79 (by norm_num)
  have p26 := p25.mul p2
  have p27 := hr 4
  have p28 := p26.mul p27
  have p29 := QR.atom (x:=t) (s:=s) (b:=b) 47 50 0.94 (by norm_num)
  have p30 := p29.mul p2
  have p31 := p30.mul p11
  have p32 := p31.mul p17
  have p33 := p28.scale 0xc350
  have p34 := p33.lift 1
  have p35 := p34.lift 3
  have p36 := p32.lift 4
  have p37 := p35.add p36 (by decide +kernel)
  have p38 := p26.mul p2
  have p39 := QR.atom (x:=t) (s:=s) (b:=b) 17 10 1.7 (by norm_num)
  have p40 := p39.scale 0x2710
  have p41 := p40.lift 1
  have p42 := p41.add p11 (by decide +kernel)
  have p43 := p38.mul p42
  have p44 := p43.mul p17
  have p45 := p37.scale 0x30d40
  have p46 := p45.lift 2
  have p47 := p44.lift 4
  have p48 := p46.add p47 (by decide +kernel)
  have p49 := QR.atom (x:=t) (s:=s) (b:=b) 19 2 9.5 (by norm_num)
  have p50 := p4.lift 4
  have p51 := p50.sub p27 (by decide +kernel)
  have p52 := p49.mul p51
  have p53 := hr 0
  have p54 := p53.mul p51
  have p55 := p52.mul p54
  have p56 := p55.mul p54
  have p57 := p48.scale 0x7d0
  have p58 := p57.lift 0
  have p59 := p58.lift 0
  have p60 := p59.lift 4
  have p61 := p60.lift 4
  have p62 := p56.lift 1
  have p63 := p62.lift 2
  have p64 := p63.lift 2
  have p65 := p64.lift 3
  have p66 := p61.add p65 (by decide +kernel)
  have p67 := QR.atom (x:=t) (s:=s) (b:=b) 0x3ef 0x7d0 0.5035 (by norm_num)
  have p68 := p67.scale 0x1388
  have p69 := p68.lift 2
  have p70 := p26.add p69 (by decide +kernel)
  have p71 := QR.atom (x:=t) (s:=s) (b:=b) 681 500 1.362 (by norm_num)
  have p72 := QR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p73 := p72.scale 0xc350
  have p74 := p73.lift 4
  have p75 := p27.sub p74 (by decide +kernel)
  have p76 := p71.mul p75
  have p77 := p70.scale 5
  have p78 := p77.lift 4
  have p79 := p76.lift 2
  have p80 := p78.add p79 (by decide +kernel)
  have p81 := QR.atom (x:=t) (s:=s) (b:=b) 0x61f 100 15.67 (by norm_num)
  have p82 := p75.mul p75
  have p83 := p82.mul p75
  have p84 := p81.mul p83
  have p85 := p80.scale 0x77359400
  have p86 := p85.lift 4
  have p87 := p86.lift 4
  have p88 := p84.lift 2
  have p89 := p87.add p88 (by decide +kernel)
  have p90 := p54.mul p89
  have p91 := p66.scale 50
  have p92 := p91.lift 4
  have p93 := p90.lift 0
  have p94 := p93.lift 1
  have p95 := p94.lift 2
  have p96 := p95.lift 3
  have p97 := p92.sub p96 (by decide +kernel)
  have p98 := p24.mul p97
  have p99 := QR.atom (x:=t) (s:=s) (b:=b) 17 20 0.85 (by norm_num)
  have p100 := p99.mul p7
  have p101 := p100.mul p2
  have p102 := p101.mul p2
  have p103 := p17.mul p17
  have p104 := p17.scale 0x186a0
  have p105 := p104.lift 3
  have p106 := p103.sub p105 (by decide +kernel)
  have p107 := p102.mul p106
  have p108 := p98.lift 3
  have p109 := p107.scale 0xba43b7400
  have p110 := p109.lift 0
  have p111 := p110.lift 0
  have p112 := p111.lift 1
  have p113 := p112.lift 2
  have p114 := p113.lift 4
  have p115 := p114.lift 4
  have p116 := p115.lift 4
  have p117 := p116.lift 4
  have p118 := p108.add p117 (by decide +kernel)
  have p119 := p2.mul p17
  have p120 := p7.scale 0x186a0
  have p121 := p120.lift 3
  have p122 := p121.sub p119 (by decide +kernel)
  have p123 := p122.mul p122
  have p124 := p54.mul p123
  have p125 := p124.scale 0x989680
  have p126 := p125.lift 0
  have p127 := p126.lift 1
  have p128 := p127.lift 2
  have p129 := p128.lift 2
  have p130 := p129.lift 4
  have p131 := p130.lift 4
  have p132 := p131.lift 4
  have p133 := p118.sub p132 (by decide +kernel)
  have p134 := p23.mul p133
  have p135 := p10.mul p6
  have p136 := p4.lift 3
  have p137 := p136.add p17 (by decide +kernel)
  have p138 := p2.mul p137
  have p139 := p27.scale 0x186a0
  have p140 := p139.lift 2
  have p141 := p140.lift 3
  have p142 := p138.lift 4
  have p143 := p141.sub p142 (by decide +kernel)
  have p144 := p7.mul p143
  have p145 := p2.mul p11
  have p146 := p144.lift 1
  have p147 := p145.scale 0x186a0
  have p148 := p147.lift 2
  have p149 := p148.lift 3
  have p150 := p149.lift 4
  have p151 := p146.sub p150 (by decide +kernel)
  have p152 := p2.mul p6
  have p153 := p152.mul p11
  have p154 := p153.mul p137
  have p155 := p151.scale 0x186a0
  have p156 := p154.lift 4
  have p157 := p155.sub p156 (by decide +kernel)
  have p158 := p135.mul p157
  have p159 := p158.mul p157
  have p160 := p159.scale 0x989680
  have p161 := p160.lift 0
  have p162 := p161.lift 0
  have p163 := p162.lift 2
  have p164 := p163.lift 3
  have p165 := p164.lift 4
  have p166 := p165.lift 4
  have p167 := p134.add p166 (by decide +kernel)
  refine p167.yes (m:=0x4ec) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=420) rfl ?_
  refine Grid.next (n:=140) rfl ?_
  refine Grid.next (n:=20) rfl ?_
  refine Grid.next (n:=5) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _
def check4 (B : Block 5) (n : ℕ) :=
  if n=0 then berry40 B else berry41 B && berry42 B
lemma sound4 (u : Fin 5 → ℝ) (B : Block 5) (n : ℕ) (h : Inside 0x186a0 B u)
    (ok : check4 B n = true) : yes field4 (u 2) (u 1) (u 3) (u 4) (u 0*(1-u 4)) := by
  unfold check4 at ok
  split at ok
  · exact Or.inl (berry40_ok u B h ok)
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
  exact Or.inr ⟨berry41_ok u B h a,berry42_ok u B h b⟩
def tree40 : Tree 5 :=
  (Bits.readTree 13 0x21084000140186a0400d8030d404019c0493e1610840001400c35061000050030d418420000a00dbbab0000500249f180002800c350804c00186a08064803d092809580493e280c68030d4080df0061a80c21080002800f420801b00124f8c000140061a861080002800f420801b00124f8c00014013d6160000a011558508000280061a8801b000c3508095802ab9ac2100005000c351003600186a1006700493e502820030d4180000400aae5400c80061a84000200493ea01160061a82000100186a500e40030d4503c30061a8103ef00c3501041b0061a85063600c3505)
lemma checked40 : tree40.run check4 ![(0,0x186a0),(0x7530,0xa028),(0x1518,0x16fb),(0,0),(0,0x186a0)] = true := by decide +kernel
def tree41 : Tree 5 :=
  (Bits.readTree 12 0x8000286021620018870ea4200004030d40400020249f0b0840001404f589610840001412b129000d804c4b560000a02ab9820130027ac4b00005039fbc400fa05b8d848000280927c080c680aae62c00014030d40600001010c8e58000283e8fa240000201b774a00640fa3e8800bc0249f02011401e848b08000281cfde2001b02dc6c2420000100dbba5003200f4245006307d1f4400008030d40c20000a00c3502006c0b71b08023c0186a02058a0249f0a09c013d620900c35018000281cfde2000040249f14017816e361200c3503000008055732c000140e7ef1210030d41840001400c350400d80e7ef1001fc02ab99402c00186a0600001007a1250032039fbc480186a0c20000a0061a830000502932e484000140061a8400d80a4cb90018800c350402fc01e849404840e7ef1005a80186a0407d00249f140d7c16e36100ea0030d4060030d42003a073f78800920061a8200ea00c350200010030d4500ce05b8d8400fa00c350101260061a8505b009eb10405f900c3505)
lemma checked41 : tree41.run check4 ![(0,0x186a0),(0x7530,0xa028),(0x1518,0x16fb),(0x186a0,0x124f80),(0,0x186a0)] = true := by decide +kernel
def tree42 : Tree 5 :=
  (Bits.readTree 1 0x100c3505)
lemma checked42 : tree42.run (fun B _ => berry40 B) ![(0,0x186a0),(0x7530,0xa028),(0x1518,0x16fb),(0x124f80,0x124f80),(0,0x186a0)] = true := by decide +kernel
theorem good4 : Good field4 := by
  refine ⟨by norm_num [field4],by norm_num [field4],by norm_num [field4],by norm_num [field4],
    by norm_num [field4],by norm_num [field4],?_⟩
  intro d h E s x ld ud nh uh ns us nx ux
  obtain ⟨t,⟨nt,ut⟩,ht⟩ := affine_unit (u:=0) (v:=1-s) (y:=x) ⟨nx,ux⟩
  rw [show x=t*(1-s) by linarith only [ht]]
  norm_num [field4] at ld ud nh uh
  constructor
  · intro e ue
    rcases e with rfl|e
    · have ok : Inside 0x186a0 ![(0,0x186a0),(0x7530,0xa028),(0x1518,0x16fb),(0,0),(0,0x186a0)] ![t,h,d,0,s] := by
        intro i;fin_cases i <;> norm_num <;> constructor <;> linarith only [nt,ut,ld,ud,nh,uh,ns,us]
      exact Tree.good (P:=fun u => yes field4 (u 2) (u 1) (u 3) (u 4) (u 0*(1-u 4)))
        sound4 _ ok checked40
    have ok : Inside 0x186a0 ![(0,0x186a0),(0x7530,0xa028),(0x1518,0x16fb),(0x186a0,0x124f80),(0,0x186a0)] ![t,h,d,E,s] := by
      intro i;fin_cases i <;> norm_num <;> constructor <;> linarith only [nt,ut,ld,ud,nh,uh,ns,us,e,ue]
    exact Tree.good (P:=fun u => yes field4 (u 2) (u 1) (u 3) (u 4) (u 0*(1-u 4)))
      sound4 _ ok checked41
  have ok : Inside 0x186a0 ![(0,0x186a0),(0x7530,0xa028),(0x1518,0x16fb),(0x124f80,0x124f80),(0,0x186a0)] ![t,h,d,12,s] := by
    intro i;fin_cases i <;> norm_num <;> constructor <;> linarith only [nt,ut,ld,ud,nh,uh,ns,us]
  exact Tree.good (P:=fun u => 0 ≤ poly field4 (u 2) (u 1) (u 3) (u 4) (u 0*(1-u 4)))
    (f:=fun B _ => berry40 B) (fun u B _ h => berry40_ok u B h) _ ok checked42
def berry50 (B : Block 5) : Bool :=
  let b := 168
  let a0 := IntWord.const 1
  let a1 := IntWord.aff b 15 (B 2).1 (B 2).2
  let a2 := a0.times (IntWord.const 0x186a0)
  let a3 := a2.bump b 15
  let a4 := a3.minus a1
  let a5 := a4.times a4
  let a6 := IntWord.const 79
  let a7 := a6.times a1
  let a8 := IntWord.aff b 1 (B 4).1 (B 4).2
  let a9 := a7.times a8
  let a10 := IntWord.const 47
  let a11 := a10.times a1
  let a12 := IntWord.aff b 75 (B 1).1 (B 1).2
  let a13 := a11.times a12
  let a14 := IntWord.aff b 5 (B 3).1 (B 3).2
  let a15 := a13.times a14
  let a16 := a9.times (IntWord.const 0xc350)
  let a17 := a16.bump b 75
  let a18 := a17.bump b 5
  let a19 := a15.bump b 1
  let a20 := a18.plus a19
  let a21 := a7.times a1
  let a22 := IntWord.const 17
  let a23 := a22.times (IntWord.const 0x2710)
  let a24 := a23.bump b 75
  let a25 := a24.plus a12
  let a26 := a21.times a25
  let a27 := a26.times a14
  let a28 := a20.times (IntWord.const 0x30d40)
  let a29 := a28.bump b 15
  let a30 := a27.bump b 1
  let a31 := a29.plus a30
  let a32 := IntWord.const 19
  let a33 := a2.bump b 1
  let a34 := a33.minus a8
  let a35 := a32.times a34
  let a36 := IntWord.aff b 150 (B 0).1 (B 0).2
  let a37 := a36.times a34
  let a38 := a35.times a37
  let a39 := a38.times a37
  let a40 := a31.times (IntWord.const 0x7d0)
  let a41 := a40.bump b 150
  let a42 := a41.bump b 150
  let a43 := a42.bump b 1
  let a44 := a43.bump b 1
  let a45 := a39.bump b 75
  let a46 := a45.bump b 15
  let a47 := a46.bump b 15
  let a48 := a47.bump b 5
  let a49 := a44.plus a48
  let a50 := IntWord.const 0x26ab
  let a51 := a50.times (IntWord.const 500)
  let a52 := a51.bump b 15
  let a53 := a7.plus a52
  let a54 := IntWord.const 363
  let a55 := IntWord.const 1
  let a56 := a55.times (IntWord.const 0xc350)
  let a57 := a56.bump b 1
  let a58 := a8.minus a57
  let a59 := a54.times a58
  let a60 := a53.times (IntWord.const 5)
  let a61 := a60.bump b 1
  let a62 := a59.times (IntWord.const 2)
  let a63 := a62.bump b 15
  let a64 := a61.plus a63
  let a65 := IntWord.const 0x5ed
  let a66 := a58.times a58
  let a67 := a66.times a58
  let a68 := a65.times a67
  let a69 := a64.times (IntWord.const 0x77359400)
  let a70 := a69.bump b 1
  let a71 := a70.bump b 1
  let a72 := a68.bump b 15
  let a73 := a71.plus a72
  let a74 := a37.times a73
  let a75 := a49.times (IntWord.const 50)
  let a76 := a75.bump b 1
  let a77 := a74.bump b 150
  let a78 := a77.bump b 75
  let a79 := a78.bump b 15
  let a80 := a79.bump b 5
  let a81 := a76.minus a80
  let a82 := a5.times a81
  let a83 := IntWord.const 17
  let a84 := a83.times a4
  let a85 := a84.times a1
  let a86 := a85.times a1
  let a87 := a14.times a14
  let a88 := a14.times (IntWord.const 0x186a0)
  let a89 := a88.bump b 5
  let a90 := a87.minus a89
  let a91 := a86.times a90
  let a92 := a82.bump b 5
  let a93 := a91.times (IntWord.const 0xba43b7400)
  let a94 := a93.bump b 150
  let a95 := a94.bump b 150
  let a96 := a95.bump b 75
  let a97 := a96.bump b 15
  let a98 := a97.bump b 1
  let a99 := a98.bump b 1
  let a100 := a99.bump b 1
  let a101 := a100.bump b 1
  let a102 := a92.plus a101
  let a103 := a1.times a14
  let a104 := a4.times (IntWord.const 0x186a0)
  let a105 := a104.bump b 5
  let a106 := a105.minus a103
  let a107 := a106.times a106
  let a108 := a37.times a107
  let a109 := a108.times (IntWord.const 0x989680)
  let a110 := a109.bump b 150
  let a111 := a110.bump b 75
  let a112 := a111.bump b 15
  let a113 := a112.bump b 15
  let a114 := a113.bump b 1
  let a115 := a114.bump b 1
  let a116 := a115.bump b 1
  let a117 := a102.minus a116
  IntWord.pass b 450 a117
lemma berry50_ok : Proves 5 0x186a0 berry50 (fun u => 0 ≤ (1-u 2)*(1-u 2)*(0.79*u 2*u 4+0.94*u 2*u 1*u 3+0.79*u 2*u 2*(1.7+u 1)*u 3+9.5*(1-u 4)*(u 0*(1-u 4))*(u 0*(1-u 4))-u 0*(1-u 4)*(0.79*u 2+0.49495+1.452*(u 4-0.5)+15.17*((u 4-0.5)*(u 4-0.5)*(u 4-0.5))))+0.85*(1-u 2)*u 2*u 2*(u 3*u 3-u 3)-u 0*(1-u 4)*((1-u 2-u 2*u 3)*(1-u 2-u 2*u 3))) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![150,75,15,5,1]
  let b := 168
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := hr 2
  have p2 := p0.scale 0x186a0
  have p3 := p2.lift 2
  have p4 := p3.sub p1 (by decide +kernel)
  have p5 := p4.mul p4
  have p6 := QR.atom (x:=t) (s:=s) (b:=b) 79 100 0.79 (by norm_num)
  have p7 := p6.mul p1
  have p8 := hr 4
  have p9 := p7.mul p8
  have p10 := QR.atom (x:=t) (s:=s) (b:=b) 47 50 0.94 (by norm_num)
  have p11 := p10.mul p1
  have p12 := hr 1
  have p13 := p11.mul p12
  have p14 := hr 3
  have p15 := p13.mul p14
  have p16 := p9.scale 0xc350
  have p17 := p16.lift 1
  have p18 := p17.lift 3
  have p19 := p15.lift 4
  have p20 := p18.add p19 (by decide +kernel)
  have p21 := p7.mul p1
  have p22 := QR.atom (x:=t) (s:=s) (b:=b) 17 10 1.7 (by norm_num)
  have p23 := p22.scale 0x2710
  have p24 := p23.lift 1
  have p25 := p24.add p12 (by decide +kernel)
  have p26 := p21.mul p25
  have p27 := p26.mul p14
  have p28 := p20.scale 0x30d40
  have p29 := p28.lift 2
  have p30 := p27.lift 4
  have p31 := p29.add p30 (by decide +kernel)
  have p32 := QR.atom (x:=t) (s:=s) (b:=b) 19 2 9.5 (by norm_num)
  have p33 := p2.lift 4
  have p34 := p33.sub p8 (by decide +kernel)
  have p35 := p32.mul p34
  have p36 := hr 0
  have p37 := p36.mul p34
  have p38 := p35.mul p37
  have p39 := p38.mul p37
  have p40 := p31.scale 0x7d0
  have p41 := p40.lift 0
  have p42 := p41.lift 0
  have p43 := p42.lift 4
  have p44 := p43.lift 4
  have p45 := p39.lift 1
  have p46 := p45.lift 2
  have p47 := p46.lift 2
  have p48 := p47.lift 3
  have p49 := p44.add p48 (by decide +kernel)
  have p50 := QR.atom (x:=t) (s:=s) (b:=b) 0x26ab 0x4e20 0.49495 (by norm_num)
  have p51 := p50.scale 500
  have p52 := p51.lift 2
  have p53 := p7.add p52 (by decide +kernel)
  have p54 := QR.atom (x:=t) (s:=s) (b:=b) 363 250 1.452 (by norm_num)
  have p55 := QR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p56 := p55.scale 0xc350
  have p57 := p56.lift 4
  have p58 := p8.sub p57 (by decide +kernel)
  have p59 := p54.mul p58
  have p60 := p53.scale 5
  have p61 := p60.lift 4
  have p62 := p59.scale 2
  have p63 := p62.lift 2
  have p64 := p61.add p63 (by decide +kernel)
  have p65 := QR.atom (x:=t) (s:=s) (b:=b) 0x5ed 100 15.17 (by norm_num)
  have p66 := p58.mul p58
  have p67 := p66.mul p58
  have p68 := p65.mul p67
  have p69 := p64.scale 0x77359400
  have p70 := p69.lift 4
  have p71 := p70.lift 4
  have p72 := p68.lift 2
  have p73 := p71.add p72 (by decide +kernel)
  have p74 := p37.mul p73
  have p75 := p49.scale 50
  have p76 := p75.lift 4
  have p77 := p74.lift 0
  have p78 := p77.lift 1
  have p79 := p78.lift 2
  have p80 := p79.lift 3
  have p81 := p76.sub p80 (by decide +kernel)
  have p82 := p5.mul p81
  have p83 := QR.atom (x:=t) (s:=s) (b:=b) 17 20 0.85 (by norm_num)
  have p84 := p83.mul p4
  have p85 := p84.mul p1
  have p86 := p85.mul p1
  have p87 := p14.mul p14
  have p88 := p14.scale 0x186a0
  have p89 := p88.lift 3
  have p90 := p87.sub p89 (by decide +kernel)
  have p91 := p86.mul p90
  have p92 := p82.lift 3
  have p93 := p91.scale 0xba43b7400
  have p94 := p93.lift 0
  have p95 := p94.lift 0
  have p96 := p95.lift 1
  have p97 := p96.lift 2
  have p98 := p97.lift 4
  have p99 := p98.lift 4
  have p100 := p99.lift 4
  have p101 := p100.lift 4
  have p102 := p92.add p101 (by decide +kernel)
  have p103 := p1.mul p14
  have p104 := p4.scale 0x186a0
  have p105 := p104.lift 3
  have p106 := p105.sub p103 (by decide +kernel)
  have p107 := p106.mul p106
  have p108 := p37.mul p107
  have p109 := p108.scale 0x989680
  have p110 := p109.lift 0
  have p111 := p110.lift 1
  have p112 := p111.lift 2
  have p113 := p112.lift 2
  have p114 := p113.lift 4
  have p115 := p114.lift 4
  have p116 := p115.lift 4
  have p117 := p102.sub p116 (by decide +kernel)
  refine p117.yes (m:=450) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=150) rfl ?_
  refine Grid.next (n:=75) rfl ?_
  refine Grid.next (n:=15) rfl ?_
  refine Grid.next (n:=5) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _
def berry51 (B : Block 5) : Bool :=
  let b := 89
  let a0 := IntWord.const 1
  let a1 := IntWord.aff b 4 (B 2).1 (B 2).2
  let a2 := a0.times (IntWord.const 0x186a0)
  let a3 := a2.bump b 4
  let a4 := a3.minus a1
  let a5 := IntWord.aff b 1 (B 4).1 (B 4).2
  let a6 := IntWord.aff b 2 (B 3).1 (B 3).2
  let a7 := a2.bump b 2
  let a8 := a7.plus a6
  let a9 := a1.times a8
  let a10 := a5.times (IntWord.const 0x186a0)
  let a11 := a10.bump b 4
  let a12 := a11.bump b 2
  let a13 := a9.bump b 1
  let a14 := a12.minus a13
  let a15 := a4.times a14
  let a16 := IntWord.aff b 12 (B 1).1 (B 1).2
  let a17 := a1.times a16
  let a18 := a15.bump b 12
  let a19 := a17.times (IntWord.const 0x186a0)
  let a20 := a19.bump b 4
  let a21 := a20.bump b 2
  let a22 := a21.bump b 1
  let a23 := a18.minus a22
  let a24 := IntWord.const 2
  let a25 := a24.times a1
  let a26 := a3.minus a25
  let a27 := a1.times a26
  let a28 := a27.times a16
  let a29 := a28.times a8
  let a30 := a23.times (IntWord.const 0x186a0)
  let a31 := a29.bump b 1
  let a32 := a30.minus a31
  IntWord.pass b 24 a32
lemma berry51_ok : Proves 5 0x186a0 berry51 (fun u => 0 ≤ (1-u 2)*(u 4-u 2*(1+u 3))-u 2*u 1-u 2*(1-2*u 2)*u 1*(1+u 3)) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![24,12,4,2,1]
  let b := 89
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := hr 2
  have p2 := p0.scale 0x186a0
  have p3 := p2.lift 2
  have p4 := p3.sub p1 (by decide +kernel)
  have p5 := hr 4
  have p6 := hr 3
  have p7 := p2.lift 3
  have p8 := p7.add p6 (by decide +kernel)
  have p9 := p1.mul p8
  have p10 := p5.scale 0x186a0
  have p11 := p10.lift 2
  have p12 := p11.lift 3
  have p13 := p9.lift 4
  have p14 := p12.sub p13 (by decide +kernel)
  have p15 := p4.mul p14
  have p16 := hr 1
  have p17 := p1.mul p16
  have p18 := p15.lift 1
  have p19 := p17.scale 0x186a0
  have p20 := p19.lift 2
  have p21 := p20.lift 3
  have p22 := p21.lift 4
  have p23 := p18.sub p22 (by decide +kernel)
  have p24 := QR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p25 := p24.mul p1
  have p26 := p3.sub p25 (by decide +kernel)
  have p27 := p1.mul p26
  have p28 := p27.mul p16
  have p29 := p28.mul p8
  have p30 := p23.scale 0x186a0
  have p31 := p29.lift 4
  have p32 := p30.sub p31 (by decide +kernel)
  refine p32.yes (m:=24) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=24) rfl ?_
  refine Grid.next (n:=12) rfl ?_
  refine Grid.next (n:=4) rfl ?_
  refine Grid.next (n:=2) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _
def berry52 (B : Block 5) : Bool :=
  let b := 239
  let a0 := IntWord.const 1
  let a1 := IntWord.const 2
  let a2 := IntWord.aff b 20 (B 2).1 (B 2).2
  let a3 := a1.times a2
  let a4 := a0.times (IntWord.const 0x186a0)
  let a5 := a4.bump b 20
  let a6 := a5.minus a3
  let a7 := a5.minus a2
  let a8 := a6.times a7
  let a9 := IntWord.const 51
  let a10 := IntWord.const 101
  let a11 := IntWord.aff b 140 (B 1).1 (B 1).2
  let a12 := a10.times a11
  let a13 := a9.times (IntWord.const 0x186a0)
  let a14 := a13.bump b 140
  let a15 := a14.minus a12
  let a16 := a2.times a15
  let a17 := IntWord.aff b 5 (B 3).1 (B 3).2
  let a18 := a16.times a17
  let a19 := a8.times (IntWord.const 0x989680)
  let a20 := a19.bump b 140
  let a21 := a20.bump b 5
  let a22 := a18.bump b 20
  let a23 := a21.plus a22
  let a24 := a7.times a7
  let a25 := IntWord.const 79
  let a26 := a25.times a2
  let a27 := IntWord.aff b 1 (B 4).1 (B 4).2
  let a28 := a26.times a27
  let a29 := IntWord.const 47
  let a30 := a29.times a2
  let a31 := a30.times a11
  let a32 := a31.times a17
  let a33 := a28.times (IntWord.const 0xc350)
  let a34 := a33.bump b 140
  let a35 := a34.bump b 5
  let a36 := a32.bump b 1
  let a37 := a35.plus a36
  let a38 := a26.times a2
  let a39 := IntWord.const 17
  let a40 := a39.times (IntWord.const 0x2710)
  let a41 := a40.bump b 140
  let a42 := a41.plus a11
  let a43 := a38.times a42
  let a44 := a43.times a17
  let a45 := a37.times (IntWord.const 0x30d40)
  let a46 := a45.bump b 20
  let a47 := a44.bump b 1
  let a48 := a46.plus a47
  let a49 := IntWord.const 19
  let a50 := a4.bump b 1
  let a51 := a50.minus a27
  let a52 := a49.times a51
  let a53 := IntWord.aff b 420 (B 0).1 (B 0).2
  let a54 := a53.times a51
  let a55 := a52.times a54
  let a56 := a55.times a54
  let a57 := a48.times (IntWord.const 0x7d0)
  let a58 := a57.bump b 420
  let a59 := a58.bump b 420
  let a60 := a59.bump b 1
  let a61 := a60.bump b 1
  let a62 := a56.bump b 140
  let a63 := a62.bump b 20
  let a64 := a63.bump b 20
  let a65 := a64.bump b 5
  let a66 := a61.plus a65
  let a67 := IntWord.const 0x26ab
  let a68 := a67.times (IntWord.const 500)
  let a69 := a68.bump b 20
  let a70 := a26.plus a69
  let a71 := IntWord.const 363
  let a72 := IntWord.const 1
  let a73 := a72.times (IntWord.const 0xc350)
  let a74 := a73.bump b 1
  let a75 := a27.minus a74
  let a76 := a71.times a75
  let a77 := a70.times (IntWord.const 5)
  let a78 := a77.bump b 1
  let a79 := a76.times (IntWord.const 2)
  let a80 := a79.bump b 20
  let a81 := a78.plus a80
  let a82 := IntWord.const 0x5ed
  let a83 := a75.times a75
  let a84 := a83.times a75
  let a85 := a82.times a84
  let a86 := a81.times (IntWord.const 0x77359400)
  let a87 := a86.bump b 1
  let a88 := a87.bump b 1
  let a89 := a85.bump b 20
  let a90 := a88.plus a89
  let a91 := a54.times a90
  let a92 := a66.times (IntWord.const 50)
  let a93 := a92.bump b 1
  let a94 := a91.bump b 420
  let a95 := a94.bump b 140
  let a96 := a95.bump b 20
  let a97 := a96.bump b 5
  let a98 := a93.minus a97
  let a99 := a24.times a98
  let a100 := IntWord.const 17
  let a101 := a100.times a7
  let a102 := a101.times a2
  let a103 := a102.times a2
  let a104 := a17.times a17
  let a105 := a17.times (IntWord.const 0x186a0)
  let a106 := a105.bump b 5
  let a107 := a104.minus a106
  let a108 := a103.times a107
  let a109 := a99.bump b 5
  let a110 := a108.times (IntWord.const 0xba43b7400)
  let a111 := a110.bump b 420
  let a112 := a111.bump b 420
  let a113 := a112.bump b 140
  let a114 := a113.bump b 20
  let a115 := a114.bump b 1
  let a116 := a115.bump b 1
  let a117 := a116.bump b 1
  let a118 := a117.bump b 1
  let a119 := a109.plus a118
  let a120 := a2.times a17
  let a121 := a7.times (IntWord.const 0x186a0)
  let a122 := a121.bump b 5
  let a123 := a122.minus a120
  let a124 := a123.times a123
  let a125 := a54.times a124
  let a126 := a125.times (IntWord.const 0x989680)
  let a127 := a126.bump b 420
  let a128 := a127.bump b 140
  let a129 := a128.bump b 20
  let a130 := a129.bump b 20
  let a131 := a130.bump b 1
  let a132 := a131.bump b 1
  let a133 := a132.bump b 1
  let a134 := a119.minus a133
  let a135 := a23.times a134
  let a136 := a10.times a6
  let a137 := a4.bump b 5
  let a138 := a137.plus a17
  let a139 := a2.times a138
  let a140 := a27.times (IntWord.const 0x186a0)
  let a141 := a140.bump b 20
  let a142 := a141.bump b 5
  let a143 := a139.bump b 1
  let a144 := a142.minus a143
  let a145 := a7.times a144
  let a146 := a2.times a11
  let a147 := a145.bump b 140
  let a148 := a146.times (IntWord.const 0x186a0)
  let a149 := a148.bump b 20
  let a150 := a149.bump b 5
  let a151 := a150.bump b 1
  let a152 := a147.minus a151
  let a153 := a2.times a6
  let a154 := a153.times a11
  let a155 := a154.times a138
  let a156 := a152.times (IntWord.const 0x186a0)
  let a157 := a155.bump b 1
  let a158 := a156.minus a157
  let a159 := a136.times a158
  let a160 := a159.times a158
  let a161 := a160.times (IntWord.const 0x989680)
  let a162 := a161.bump b 420
  let a163 := a162.bump b 420
  let a164 := a163.bump b 20
  let a165 := a164.bump b 5
  let a166 := a165.bump b 1
  let a167 := a166.bump b 1
  let a168 := a135.plus a167
  IntWord.pass b 0x4ec a168
lemma berry52_ok : Proves 5 0x186a0 berry52 (fun u => 0 ≤ ((1-2*u 2)*(1-u 2)+u 2*(0.51-1.01*u 1)*u 3)*((1-u 2)*(1-u 2)*(0.79*u 2*u 4+0.94*u 2*u 1*u 3+0.79*u 2*u 2*(1.7+u 1)*u 3+9.5*(1-u 4)*(u 0*(1-u 4))*(u 0*(1-u 4))-u 0*(1-u 4)*(0.79*u 2+0.49495+1.452*(u 4-0.5)+15.17*((u 4-0.5)*(u 4-0.5)*(u 4-0.5))))+0.85*(1-u 2)*u 2*u 2*(u 3*u 3-u 3)-u 0*(1-u 4)*((1-u 2-u 2*u 3)*(1-u 2-u 2*u 3)))+1.01*(1-2*u 2)*((1-u 2)*(u 4-u 2*(1+u 3))-u 2*u 1-u 2*(1-2*u 2)*u 1*(1+u 3))*((1-u 2)*(u 4-u 2*(1+u 3))-u 2*u 1-u 2*(1-2*u 2)*u 1*(1+u 3))) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![420,140,20,5,1]
  let b := 239
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := QR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p2 := hr 2
  have p3 := p1.mul p2
  have p4 := p0.scale 0x186a0
  have p5 := p4.lift 2
  have p6 := p5.sub p3 (by decide +kernel)
  have p7 := p5.sub p2 (by decide +kernel)
  have p8 := p6.mul p7
  have p9 := QR.atom (x:=t) (s:=s) (b:=b) 51 100 0.51 (by norm_num)
  have p10 := QR.atom (x:=t) (s:=s) (b:=b) 101 100 1.01 (by norm_num)
  have p11 := hr 1
  have p12 := p10.mul p11
  have p13 := p9.scale 0x186a0
  have p14 := p13.lift 1
  have p15 := p14.sub p12 (by decide +kernel)
  have p16 := p2.mul p15
  have p17 := hr 3
  have p18 := p16.mul p17
  have p19 := p8.scale 0x989680
  have p20 := p19.lift 1
  have p21 := p20.lift 3
  have p22 := p18.lift 2
  have p23 := p21.add p22 (by decide +kernel)
  have p24 := p7.mul p7
  have p25 := QR.atom (x:=t) (s:=s) (b:=b) 79 100 0.79 (by norm_num)
  have p26 := p25.mul p2
  have p27 := hr 4
  have p28 := p26.mul p27
  have p29 := QR.atom (x:=t) (s:=s) (b:=b) 47 50 0.94 (by norm_num)
  have p30 := p29.mul p2
  have p31 := p30.mul p11
  have p32 := p31.mul p17
  have p33 := p28.scale 0xc350
  have p34 := p33.lift 1
  have p35 := p34.lift 3
  have p36 := p32.lift 4
  have p37 := p35.add p36 (by decide +kernel)
  have p38 := p26.mul p2
  have p39 := QR.atom (x:=t) (s:=s) (b:=b) 17 10 1.7 (by norm_num)
  have p40 := p39.scale 0x2710
  have p41 := p40.lift 1
  have p42 := p41.add p11 (by decide +kernel)
  have p43 := p38.mul p42
  have p44 := p43.mul p17
  have p45 := p37.scale 0x30d40
  have p46 := p45.lift 2
  have p47 := p44.lift 4
  have p48 := p46.add p47 (by decide +kernel)
  have p49 := QR.atom (x:=t) (s:=s) (b:=b) 19 2 9.5 (by norm_num)
  have p50 := p4.lift 4
  have p51 := p50.sub p27 (by decide +kernel)
  have p52 := p49.mul p51
  have p53 := hr 0
  have p54 := p53.mul p51
  have p55 := p52.mul p54
  have p56 := p55.mul p54
  have p57 := p48.scale 0x7d0
  have p58 := p57.lift 0
  have p59 := p58.lift 0
  have p60 := p59.lift 4
  have p61 := p60.lift 4
  have p62 := p56.lift 1
  have p63 := p62.lift 2
  have p64 := p63.lift 2
  have p65 := p64.lift 3
  have p66 := p61.add p65 (by decide +kernel)
  have p67 := QR.atom (x:=t) (s:=s) (b:=b) 0x26ab 0x4e20 0.49495 (by norm_num)
  have p68 := p67.scale 500
  have p69 := p68.lift 2
  have p70 := p26.add p69 (by decide +kernel)
  have p71 := QR.atom (x:=t) (s:=s) (b:=b) 363 250 1.452 (by norm_num)
  have p72 := QR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p73 := p72.scale 0xc350
  have p74 := p73.lift 4
  have p75 := p27.sub p74 (by decide +kernel)
  have p76 := p71.mul p75
  have p77 := p70.scale 5
  have p78 := p77.lift 4
  have p79 := p76.scale 2
  have p80 := p79.lift 2
  have p81 := p78.add p80 (by decide +kernel)
  have p82 := QR.atom (x:=t) (s:=s) (b:=b) 0x5ed 100 15.17 (by norm_num)
  have p83 := p75.mul p75
  have p84 := p83.mul p75
  have p85 := p82.mul p84
  have p86 := p81.scale 0x77359400
  have p87 := p86.lift 4
  have p88 := p87.lift 4
  have p89 := p85.lift 2
  have p90 := p88.add p89 (by decide +kernel)
  have p91 := p54.mul p90
  have p92 := p66.scale 50
  have p93 := p92.lift 4
  have p94 := p91.lift 0
  have p95 := p94.lift 1
  have p96 := p95.lift 2
  have p97 := p96.lift 3
  have p98 := p93.sub p97 (by decide +kernel)
  have p99 := p24.mul p98
  have p100 := QR.atom (x:=t) (s:=s) (b:=b) 17 20 0.85 (by norm_num)
  have p101 := p100.mul p7
  have p102 := p101.mul p2
  have p103 := p102.mul p2
  have p104 := p17.mul p17
  have p105 := p17.scale 0x186a0
  have p106 := p105.lift 3
  have p107 := p104.sub p106 (by decide +kernel)
  have p108 := p103.mul p107
  have p109 := p99.lift 3
  have p110 := p108.scale 0xba43b7400
  have p111 := p110.lift 0
  have p112 := p111.lift 0
  have p113 := p112.lift 1
  have p114 := p113.lift 2
  have p115 := p114.lift 4
  have p116 := p115.lift 4
  have p117 := p116.lift 4
  have p118 := p117.lift 4
  have p119 := p109.add p118 (by decide +kernel)
  have p120 := p2.mul p17
  have p121 := p7.scale 0x186a0
  have p122 := p121.lift 3
  have p123 := p122.sub p120 (by decide +kernel)
  have p124 := p123.mul p123
  have p125 := p54.mul p124
  have p126 := p125.scale 0x989680
  have p127 := p126.lift 0
  have p128 := p127.lift 1
  have p129 := p128.lift 2
  have p130 := p129.lift 2
  have p131 := p130.lift 4
  have p132 := p131.lift 4
  have p133 := p132.lift 4
  have p134 := p119.sub p133 (by decide +kernel)
  have p135 := p23.mul p134
  have p136 := p10.mul p6
  have p137 := p4.lift 3
  have p138 := p137.add p17 (by decide +kernel)
  have p139 := p2.mul p138
  have p140 := p27.scale 0x186a0
  have p141 := p140.lift 2
  have p142 := p141.lift 3
  have p143 := p139.lift 4
  have p144 := p142.sub p143 (by decide +kernel)
  have p145 := p7.mul p144
  have p146 := p2.mul p11
  have p147 := p145.lift 1
  have p148 := p146.scale 0x186a0
  have p149 := p148.lift 2
  have p150 := p149.lift 3
  have p151 := p150.lift 4
  have p152 := p147.sub p151 (by decide +kernel)
  have p153 := p2.mul p6
  have p154 := p153.mul p11
  have p155 := p154.mul p138
  have p156 := p152.scale 0x186a0
  have p157 := p155.lift 4
  have p158 := p156.sub p157 (by decide +kernel)
  have p159 := p136.mul p158
  have p160 := p159.mul p158
  have p161 := p160.scale 0x989680
  have p162 := p161.lift 0
  have p163 := p162.lift 0
  have p164 := p163.lift 2
  have p165 := p164.lift 3
  have p166 := p165.lift 4
  have p167 := p166.lift 4
  have p168 := p135.add p167 (by decide +kernel)
  refine p168.yes (m:=0x4ec) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=420) rfl ?_
  refine Grid.next (n:=140) rfl ?_
  refine Grid.next (n:=20) rfl ?_
  refine Grid.next (n:=5) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _
def check5 (B : Block 5) (n : ℕ) :=
  if n=0 then berry50 B else berry51 B && berry52 B
lemma sound5 (u : Fin 5 → ℝ) (B : Block 5) (n : ℕ) (h : Inside 0x186a0 B u)
    (ok : check5 B n = true) : yes field5 (u 2) (u 1) (u 3) (u 4) (u 0*(1-u 4)) := by
  unfold check5 at ok
  split at ok
  · exact Or.inl (berry50_ok u B h ok)
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
  exact Or.inr ⟨berry51_ok u B h a,berry52_ok u B h b⟩
def tree50 : Tree 5 :=
  (Bits.readTree 11 0x4210800028030d40801b0061a80803380927c2c2108000280186a0c20000a0061a830840001400927c61080002800f420801b00124f880338036eeac000140061a8403e800c350404ac01e849406340249f1407bc0186a040880030d406108400014007a10400d800927c60000a0030d4308000280124f8c20000a00186a2006c0030d42013000aae6b084000140030d4400d80061a84019c0124f9407bc00c35060030d42003a0061a82000100186a500760030d4502c20061a8102ee00c3501031a0061a85059700c3505)
lemma checked50 : tree50.run check5 ![(0,0x186a0),(0xa028,0xb5a4),(0x1518,0x16fb),(0,0),(0,0x186a0)] = true := by decide +kernel
def tree51 : Tree 5 :=
  (Bits.readTree 12 0x80aae62800040493e161080002809eb12c210800028256252001b009896ac000140557304026004f58960000a073f78801f40b71b09000050124f81018d0155cc5800028061a80c0000202191cb0000507d1f440000807a122c20000a073f788006c0b71b090000507d1f440000807a122c20000a00c3502006c0b71b0801800186a0203bc0249f0a07f213d620900005039fbc4000080493e2802f02dc6c240186a060000100aae658000281cfde2420000a0061a82006c073f78800c400c35030000502932e40000803d092802f01cfde24000140a4cb920000a05265c800620061a83000008036eea8019014997240001408339d000c40a4cb90017400c3504039c01e849406840e7ef1007340186a040a0c0249f140e8016e36100fa4030d4060030d42003a0061a820092073f78800ea00c350200010030d4500ce05b8d8400fa00c350101260061a8505f109eb104061d00c3505)
lemma checked51 : tree51.run check5 ![(0,0x186a0),(0xa028,0xb5a4),(0x1518,0x16fb),(0x186a0,0x124f80),(0,0x186a0)] = true := by decide +kernel
def tree52 : Tree 5 :=
  (Bits.readTree 1 0x100c3505)
lemma checked52 : tree52.run (fun B _ => berry50 B) ![(0,0x186a0),(0xa028,0xb5a4),(0x1518,0x16fb),(0x124f80,0x124f80),(0,0x186a0)] = true := by decide +kernel
theorem good5 : Good field5 := by
  refine ⟨by norm_num [field5],by norm_num [field5],by norm_num [field5],by norm_num [field5],
    by norm_num [field5],by norm_num [field5],?_⟩
  intro d h E s x ld ud nh uh ns us nx ux
  obtain ⟨t,⟨nt,ut⟩,ht⟩ := affine_unit (u:=0) (v:=1-s) (y:=x) ⟨nx,ux⟩
  rw [show x=t*(1-s) by linarith only [ht]]
  norm_num [field5] at ld ud nh uh
  constructor
  · intro e ue
    rcases e with rfl|e
    · have ok : Inside 0x186a0 ![(0,0x186a0),(0xa028,0xb5a4),(0x1518,0x16fb),(0,0),(0,0x186a0)] ![t,h,d,0,s] := by
        intro i;fin_cases i <;> norm_num <;> constructor <;> linarith only [nt,ut,ld,ud,nh,uh,ns,us]
      exact Tree.good (P:=fun u => yes field5 (u 2) (u 1) (u 3) (u 4) (u 0*(1-u 4)))
        sound5 _ ok checked50
    have ok : Inside 0x186a0 ![(0,0x186a0),(0xa028,0xb5a4),(0x1518,0x16fb),(0x186a0,0x124f80),(0,0x186a0)] ![t,h,d,E,s] := by
      intro i;fin_cases i <;> norm_num <;> constructor <;> linarith only [nt,ut,ld,ud,nh,uh,ns,us,e,ue]
    exact Tree.good (P:=fun u => yes field5 (u 2) (u 1) (u 3) (u 4) (u 0*(1-u 4)))
      sound5 _ ok checked51
  have ok : Inside 0x186a0 ![(0,0x186a0),(0xa028,0xb5a4),(0x1518,0x16fb),(0x124f80,0x124f80),(0,0x186a0)] ![t,h,d,12,s] := by
    intro i;fin_cases i <;> norm_num <;> constructor <;> linarith only [nt,ut,ld,ud,nh,uh,ns,us]
  exact Tree.good (P:=fun u => 0 ≤ poly field5 (u 2) (u 1) (u 3) (u 4) (u 0*(1-u 4)))
    (f:=fun B _ => berry50 B) (fun u B _ h => berry50_ok u B h) _ ok checked52
def berry60 (B : Block 5) : Bool :=
  let b := 167
  let a0 := IntWord.const 1
  let a1 := IntWord.aff b 15 (B 2).1 (B 2).2
  let a2 := a0.times (IntWord.const 0x186a0)
  let a3 := a2.bump b 15
  let a4 := a3.minus a1
  let a5 := a4.times a4
  let a6 := IntWord.const 79
  let a7 := a6.times a1
  let a8 := IntWord.aff b 1 (B 4).1 (B 4).2
  let a9 := a7.times a8
  let a10 := IntWord.const 47
  let a11 := a10.times a1
  let a12 := IntWord.aff b 75 (B 1).1 (B 1).2
  let a13 := a11.times a12
  let a14 := IntWord.aff b 5 (B 3).1 (B 3).2
  let a15 := a13.times a14
  let a16 := a9.times (IntWord.const 0xc350)
  let a17 := a16.bump b 75
  let a18 := a17.bump b 5
  let a19 := a15.bump b 1
  let a20 := a18.plus a19
  let a21 := a7.times a1
  let a22 := IntWord.const 17
  let a23 := a22.times (IntWord.const 0x2710)
  let a24 := a23.bump b 75
  let a25 := a24.plus a12
  let a26 := a21.times a25
  let a27 := a26.times a14
  let a28 := a20.times (IntWord.const 0x30d40)
  let a29 := a28.bump b 15
  let a30 := a27.bump b 1
  let a31 := a29.plus a30
  let a32 := IntWord.const 19
  let a33 := a2.bump b 1
  let a34 := a33.minus a8
  let a35 := a32.times a34
  let a36 := IntWord.aff b 150 (B 0).1 (B 0).2
  let a37 := a36.times a34
  let a38 := a35.times a37
  let a39 := a38.times a37
  let a40 := a31.times (IntWord.const 0x7d0)
  let a41 := a40.bump b 150
  let a42 := a41.bump b 150
  let a43 := a42.bump b 1
  let a44 := a43.bump b 1
  let a45 := a39.bump b 75
  let a46 := a45.bump b 15
  let a47 := a46.bump b 15
  let a48 := a47.bump b 5
  let a49 := a44.plus a48
  let a50 := IntWord.const 0x4cab
  let a51 := a50.times (IntWord.const 250)
  let a52 := a51.bump b 15
  let a53 := a7.plus a52
  let a54 := IntWord.const 379
  let a55 := IntWord.const 1
  let a56 := a55.times (IntWord.const 0xc350)
  let a57 := a56.bump b 1
  let a58 := a8.minus a57
  let a59 := a54.times a58
  let a60 := a53.times (IntWord.const 5)
  let a61 := a60.bump b 1
  let a62 := a59.times (IntWord.const 2)
  let a63 := a62.bump b 15
  let a64 := a61.plus a63
  let a65 := IntWord.const 369
  let a66 := a58.times a58
  let a67 := a66.times a58
  let a68 := a65.times a67
  let a69 := a64.times (IntWord.const 0x1dcd6500)
  let a70 := a69.bump b 1
  let a71 := a70.bump b 1
  let a72 := a68.bump b 15
  let a73 := a71.plus a72
  let a74 := a37.times a73
  let a75 := a49.times (IntWord.const 25)
  let a76 := a75.bump b 1
  let a77 := a74.times (IntWord.const 2)
  let a78 := a77.bump b 150
  let a79 := a78.bump b 75
  let a80 := a79.bump b 15
  let a81 := a80.bump b 5
  let a82 := a76.minus a81
  let a83 := a5.times a82
  let a84 := IntWord.const 17
  let a85 := a84.times a4
  let a86 := a85.times a1
  let a87 := a86.times a1
  let a88 := a14.times a14
  let a89 := a14.times (IntWord.const 0x186a0)
  let a90 := a89.bump b 5
  let a91 := a88.minus a90
  let a92 := a87.times a91
  let a93 := a83.bump b 5
  let a94 := a92.times (IntWord.const 0x5d21dba00)
  let a95 := a94.bump b 150
  let a96 := a95.bump b 150
  let a97 := a96.bump b 75
  let a98 := a97.bump b 15
  let a99 := a98.bump b 1
  let a100 := a99.bump b 1
  let a101 := a100.bump b 1
  let a102 := a101.bump b 1
  let a103 := a93.plus a102
  let a104 := a1.times a14
  let a105 := a4.times (IntWord.const 0x186a0)
  let a106 := a105.bump b 5
  let a107 := a106.minus a104
  let a108 := a107.times a107
  let a109 := a37.times a108
  let a110 := a109.times (IntWord.const 0x4c4b40)
  let a111 := a110.bump b 150
  let a112 := a111.bump b 75
  let a113 := a112.bump b 15
  let a114 := a113.bump b 15
  let a115 := a114.bump b 1
  let a116 := a115.bump b 1
  let a117 := a116.bump b 1
  let a118 := a103.minus a117
  IntWord.pass b 450 a118
lemma berry60_ok : Proves 5 0x186a0 berry60 (fun u => 0 ≤ (1-u 2)*(1-u 2)*(0.79*u 2*u 4+0.94*u 2*u 1*u 3+0.79*u 2*u 2*(1.7+u 1)*u 3+9.5*(1-u 4)*(u 0*(1-u 4))*(u 0*(1-u 4))-u 0*(1-u 4)*(0.79*u 2+0.490675+1.516*(u 4-0.5)+14.76*((u 4-0.5)*(u 4-0.5)*(u 4-0.5))))+0.85*(1-u 2)*u 2*u 2*(u 3*u 3-u 3)-u 0*(1-u 4)*((1-u 2-u 2*u 3)*(1-u 2-u 2*u 3))) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![150,75,15,5,1]
  let b := 167
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := hr 2
  have p2 := p0.scale 0x186a0
  have p3 := p2.lift 2
  have p4 := p3.sub p1 (by decide +kernel)
  have p5 := p4.mul p4
  have p6 := QR.atom (x:=t) (s:=s) (b:=b) 79 100 0.79 (by norm_num)
  have p7 := p6.mul p1
  have p8 := hr 4
  have p9 := p7.mul p8
  have p10 := QR.atom (x:=t) (s:=s) (b:=b) 47 50 0.94 (by norm_num)
  have p11 := p10.mul p1
  have p12 := hr 1
  have p13 := p11.mul p12
  have p14 := hr 3
  have p15 := p13.mul p14
  have p16 := p9.scale 0xc350
  have p17 := p16.lift 1
  have p18 := p17.lift 3
  have p19 := p15.lift 4
  have p20 := p18.add p19 (by decide +kernel)
  have p21 := p7.mul p1
  have p22 := QR.atom (x:=t) (s:=s) (b:=b) 17 10 1.7 (by norm_num)
  have p23 := p22.scale 0x2710
  have p24 := p23.lift 1
  have p25 := p24.add p12 (by decide +kernel)
  have p26 := p21.mul p25
  have p27 := p26.mul p14
  have p28 := p20.scale 0x30d40
  have p29 := p28.lift 2
  have p30 := p27.lift 4
  have p31 := p29.add p30 (by decide +kernel)
  have p32 := QR.atom (x:=t) (s:=s) (b:=b) 19 2 9.5 (by norm_num)
  have p33 := p2.lift 4
  have p34 := p33.sub p8 (by decide +kernel)
  have p35 := p32.mul p34
  have p36 := hr 0
  have p37 := p36.mul p34
  have p38 := p35.mul p37
  have p39 := p38.mul p37
  have p40 := p31.scale 0x7d0
  have p41 := p40.lift 0
  have p42 := p41.lift 0
  have p43 := p42.lift 4
  have p44 := p43.lift 4
  have p45 := p39.lift 1
  have p46 := p45.lift 2
  have p47 := p46.lift 2
  have p48 := p47.lift 3
  have p49 := p44.add p48 (by decide +kernel)
  have p50 := QR.atom (x:=t) (s:=s) (b:=b) 0x4cab 0x9c40 0.490675 (by norm_num)
  have p51 := p50.scale 250
  have p52 := p51.lift 2
  have p53 := p7.add p52 (by decide +kernel)
  have p54 := QR.atom (x:=t) (s:=s) (b:=b) 379 250 1.516 (by norm_num)
  have p55 := QR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p56 := p55.scale 0xc350
  have p57 := p56.lift 4
  have p58 := p8.sub p57 (by decide +kernel)
  have p59 := p54.mul p58
  have p60 := p53.scale 5
  have p61 := p60.lift 4
  have p62 := p59.scale 2
  have p63 := p62.lift 2
  have p64 := p61.add p63 (by decide +kernel)
  have p65 := QR.atom (x:=t) (s:=s) (b:=b) 369 25 14.76 (by norm_num)
  have p66 := p58.mul p58
  have p67 := p66.mul p58
  have p68 := p65.mul p67
  have p69 := p64.scale 0x1dcd6500
  have p70 := p69.lift 4
  have p71 := p70.lift 4
  have p72 := p68.lift 2
  have p73 := p71.add p72 (by decide +kernel)
  have p74 := p37.mul p73
  have p75 := p49.scale 25
  have p76 := p75.lift 4
  have p77 := p74.scale 2
  have p78 := p77.lift 0
  have p79 := p78.lift 1
  have p80 := p79.lift 2
  have p81 := p80.lift 3
  have p82 := p76.sub p81 (by decide +kernel)
  have p83 := p5.mul p82
  have p84 := QR.atom (x:=t) (s:=s) (b:=b) 17 20 0.85 (by norm_num)
  have p85 := p84.mul p4
  have p86 := p85.mul p1
  have p87 := p86.mul p1
  have p88 := p14.mul p14
  have p89 := p14.scale 0x186a0
  have p90 := p89.lift 3
  have p91 := p88.sub p90 (by decide +kernel)
  have p92 := p87.mul p91
  have p93 := p83.lift 3
  have p94 := p92.scale 0x5d21dba00
  have p95 := p94.lift 0
  have p96 := p95.lift 0
  have p97 := p96.lift 1
  have p98 := p97.lift 2
  have p99 := p98.lift 4
  have p100 := p99.lift 4
  have p101 := p100.lift 4
  have p102 := p101.lift 4
  have p103 := p93.add p102 (by decide +kernel)
  have p104 := p1.mul p14
  have p105 := p4.scale 0x186a0
  have p106 := p105.lift 3
  have p107 := p106.sub p104 (by decide +kernel)
  have p108 := p107.mul p107
  have p109 := p37.mul p108
  have p110 := p109.scale 0x4c4b40
  have p111 := p110.lift 0
  have p112 := p111.lift 1
  have p113 := p112.lift 2
  have p114 := p113.lift 2
  have p115 := p114.lift 4
  have p116 := p115.lift 4
  have p117 := p116.lift 4
  have p118 := p103.sub p117 (by decide +kernel)
  refine p118.yes (m:=450) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=150) rfl ?_
  refine Grid.next (n:=75) rfl ?_
  refine Grid.next (n:=15) rfl ?_
  refine Grid.next (n:=5) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _
def berry61 (B : Block 5) : Bool :=
  let b := 89
  let a0 := IntWord.const 1
  let a1 := IntWord.aff b 4 (B 2).1 (B 2).2
  let a2 := a0.times (IntWord.const 0x186a0)
  let a3 := a2.bump b 4
  let a4 := a3.minus a1
  let a5 := IntWord.aff b 1 (B 4).1 (B 4).2
  let a6 := IntWord.aff b 2 (B 3).1 (B 3).2
  let a7 := a2.bump b 2
  let a8 := a7.plus a6
  let a9 := a1.times a8
  let a10 := a5.times (IntWord.const 0x186a0)
  let a11 := a10.bump b 4
  let a12 := a11.bump b 2
  let a13 := a9.bump b 1
  let a14 := a12.minus a13
  let a15 := a4.times a14
  let a16 := IntWord.aff b 12 (B 1).1 (B 1).2
  let a17 := a1.times a16
  let a18 := a15.bump b 12
  let a19 := a17.times (IntWord.const 0x186a0)
  let a20 := a19.bump b 4
  let a21 := a20.bump b 2
  let a22 := a21.bump b 1
  let a23 := a18.minus a22
  let a24 := IntWord.const 2
  let a25 := a24.times a1
  let a26 := a3.minus a25
  let a27 := a1.times a26
  let a28 := a27.times a16
  let a29 := a28.times a8
  let a30 := a23.times (IntWord.const 0x186a0)
  let a31 := a29.bump b 1
  let a32 := a30.minus a31
  IntWord.pass b 24 a32
lemma berry61_ok : Proves 5 0x186a0 berry61 (fun u => 0 ≤ (1-u 2)*(u 4-u 2*(1+u 3))-u 2*u 1-u 2*(1-2*u 2)*u 1*(1+u 3)) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![24,12,4,2,1]
  let b := 89
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := hr 2
  have p2 := p0.scale 0x186a0
  have p3 := p2.lift 2
  have p4 := p3.sub p1 (by decide +kernel)
  have p5 := hr 4
  have p6 := hr 3
  have p7 := p2.lift 3
  have p8 := p7.add p6 (by decide +kernel)
  have p9 := p1.mul p8
  have p10 := p5.scale 0x186a0
  have p11 := p10.lift 2
  have p12 := p11.lift 3
  have p13 := p9.lift 4
  have p14 := p12.sub p13 (by decide +kernel)
  have p15 := p4.mul p14
  have p16 := hr 1
  have p17 := p1.mul p16
  have p18 := p15.lift 1
  have p19 := p17.scale 0x186a0
  have p20 := p19.lift 2
  have p21 := p20.lift 3
  have p22 := p21.lift 4
  have p23 := p18.sub p22 (by decide +kernel)
  have p24 := QR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p25 := p24.mul p1
  have p26 := p3.sub p25 (by decide +kernel)
  have p27 := p1.mul p26
  have p28 := p27.mul p16
  have p29 := p28.mul p8
  have p30 := p23.scale 0x186a0
  have p31 := p29.lift 4
  have p32 := p30.sub p31 (by decide +kernel)
  refine p32.yes (m:=24) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=24) rfl ?_
  refine Grid.next (n:=12) rfl ?_
  refine Grid.next (n:=4) rfl ?_
  refine Grid.next (n:=2) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _
def berry62 (B : Block 5) : Bool :=
  let b := 242
  let a0 := IntWord.const 1
  let a1 := IntWord.const 2
  let a2 := IntWord.aff b 20 (B 2).1 (B 2).2
  let a3 := a1.times a2
  let a4 := a0.times (IntWord.const 0x186a0)
  let a5 := a4.bump b 20
  let a6 := a5.minus a3
  let a7 := a5.minus a2
  let a8 := a6.times a7
  let a9 := IntWord.const 51
  let a10 := IntWord.const 0x3fb
  let a11 := IntWord.aff b 140 (B 1).1 (B 1).2
  let a12 := a10.times a11
  let a13 := a9.times (IntWord.const 0xf4240)
  let a14 := a13.bump b 140
  let a15 := a14.minus a12
  let a16 := a2.times a15
  let a17 := IntWord.aff b 5 (B 3).1 (B 3).2
  let a18 := a16.times a17
  let a19 := a8.times (IntWord.const 0x5f5e100)
  let a20 := a19.bump b 140
  let a21 := a20.bump b 5
  let a22 := a18.bump b 20
  let a23 := a21.plus a22
  let a24 := a7.times a7
  let a25 := IntWord.const 79
  let a26 := a25.times a2
  let a27 := IntWord.aff b 1 (B 4).1 (B 4).2
  let a28 := a26.times a27
  let a29 := IntWord.const 47
  let a30 := a29.times a2
  let a31 := a30.times a11
  let a32 := a31.times a17
  let a33 := a28.times (IntWord.const 0xc350)
  let a34 := a33.bump b 140
  let a35 := a34.bump b 5
  let a36 := a32.bump b 1
  let a37 := a35.plus a36
  let a38 := a26.times a2
  let a39 := IntWord.const 17
  let a40 := a39.times (IntWord.const 0x2710)
  let a41 := a40.bump b 140
  let a42 := a41.plus a11
  let a43 := a38.times a42
  let a44 := a43.times a17
  let a45 := a37.times (IntWord.const 0x30d40)
  let a46 := a45.bump b 20
  let a47 := a44.bump b 1
  let a48 := a46.plus a47
  let a49 := IntWord.const 19
  let a50 := a4.bump b 1
  let a51 := a50.minus a27
  let a52 := a49.times a51
  let a53 := IntWord.aff b 420 (B 0).1 (B 0).2
  let a54 := a53.times a51
  let a55 := a52.times a54
  let a56 := a55.times a54
  let a57 := a48.times (IntWord.const 0x7d0)
  let a58 := a57.bump b 420
  let a59 := a58.bump b 420
  let a60 := a59.bump b 1
  let a61 := a60.bump b 1
  let a62 := a56.bump b 140
  let a63 := a62.bump b 20
  let a64 := a63.bump b 20
  let a65 := a64.bump b 5
  let a66 := a61.plus a65
  let a67 := IntWord.const 0x4cab
  let a68 := a67.times (IntWord.const 250)
  let a69 := a68.bump b 20
  let a70 := a26.plus a69
  let a71 := IntWord.const 379
  let a72 := IntWord.const 1
  let a73 := a72.times (IntWord.const 0xc350)
  let a74 := a73.bump b 1
  let a75 := a27.minus a74
  let a76 := a71.times a75
  let a77 := a70.times (IntWord.const 5)
  let a78 := a77.bump b 1
  let a79 := a76.times (IntWord.const 2)
  let a80 := a79.bump b 20
  let a81 := a78.plus a80
  let a82 := IntWord.const 369
  let a83 := a75.times a75
  let a84 := a83.times a75
  let a85 := a82.times a84
  let a86 := a81.times (IntWord.const 0x1dcd6500)
  let a87 := a86.bump b 1
  let a88 := a87.bump b 1
  let a89 := a85.bump b 20
  let a90 := a88.plus a89
  let a91 := a54.times a90
  let a92 := a66.times (IntWord.const 25)
  let a93 := a92.bump b 1
  let a94 := a91.times (IntWord.const 2)
  let a95 := a94.bump b 420
  let a96 := a95.bump b 140
  let a97 := a96.bump b 20
  let a98 := a97.bump b 5
  let a99 := a93.minus a98
  let a100 := a24.times a99
  let a101 := IntWord.const 17
  let a102 := a101.times a7
  let a103 := a102.times a2
  let a104 := a103.times a2
  let a105 := a17.times a17
  let a106 := a17.times (IntWord.const 0x186a0)
  let a107 := a106.bump b 5
  let a108 := a105.minus a107
  let a109 := a104.times a108
  let a110 := a100.bump b 5
  let a111 := a109.times (IntWord.const 0x5d21dba00)
  let a112 := a111.bump b 420
  let a113 := a112.bump b 420
  let a114 := a113.bump b 140
  let a115 := a114.bump b 20
  let a116 := a115.bump b 1
  let a117 := a116.bump b 1
  let a118 := a117.bump b 1
  let a119 := a118.bump b 1
  let a120 := a110.plus a119
  let a121 := a2.times a17
  let a122 := a7.times (IntWord.const 0x186a0)
  let a123 := a122.bump b 5
  let a124 := a123.minus a121
  let a125 := a124.times a124
  let a126 := a54.times a125
  let a127 := a126.times (IntWord.const 0x4c4b40)
  let a128 := a127.bump b 420
  let a129 := a128.bump b 140
  let a130 := a129.bump b 20
  let a131 := a130.bump b 20
  let a132 := a131.bump b 1
  let a133 := a132.bump b 1
  let a134 := a133.bump b 1
  let a135 := a120.minus a134
  let a136 := a23.times a135
  let a137 := a10.times a6
  let a138 := a4.bump b 5
  let a139 := a138.plus a17
  let a140 := a2.times a139
  let a141 := a27.times (IntWord.const 0x186a0)
  let a142 := a141.bump b 20
  let a143 := a142.bump b 5
  let a144 := a140.bump b 1
  let a145 := a143.minus a144
  let a146 := a7.times a145
  let a147 := a2.times a11
  let a148 := a146.bump b 140
  let a149 := a147.times (IntWord.const 0x186a0)
  let a150 := a149.bump b 20
  let a151 := a150.bump b 5
  let a152 := a151.bump b 1
  let a153 := a148.minus a152
  let a154 := a2.times a6
  let a155 := a154.times a11
  let a156 := a155.times a139
  let a157 := a153.times (IntWord.const 0x186a0)
  let a158 := a156.bump b 1
  let a159 := a157.minus a158
  let a160 := a137.times a159
  let a161 := a160.times a159
  let a162 := a161.times (IntWord.const 0x4c4b40)
  let a163 := a162.bump b 420
  let a164 := a163.bump b 420
  let a165 := a164.bump b 20
  let a166 := a165.bump b 5
  let a167 := a166.bump b 1
  let a168 := a167.bump b 1
  let a169 := a136.plus a168
  IntWord.pass b 0x4ec a169
lemma berry62_ok : Proves 5 0x186a0 berry62 (fun u => 0 ≤ ((1-2*u 2)*(1-u 2)+u 2*(0.51-1.019*u 1)*u 3)*((1-u 2)*(1-u 2)*(0.79*u 2*u 4+0.94*u 2*u 1*u 3+0.79*u 2*u 2*(1.7+u 1)*u 3+9.5*(1-u 4)*(u 0*(1-u 4))*(u 0*(1-u 4))-u 0*(1-u 4)*(0.79*u 2+0.490675+1.516*(u 4-0.5)+14.76*((u 4-0.5)*(u 4-0.5)*(u 4-0.5))))+0.85*(1-u 2)*u 2*u 2*(u 3*u 3-u 3)-u 0*(1-u 4)*((1-u 2-u 2*u 3)*(1-u 2-u 2*u 3)))+1.019*(1-2*u 2)*((1-u 2)*(u 4-u 2*(1+u 3))-u 2*u 1-u 2*(1-2*u 2)*u 1*(1+u 3))*((1-u 2)*(u 4-u 2*(1+u 3))-u 2*u 1-u 2*(1-2*u 2)*u 1*(1+u 3))) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![420,140,20,5,1]
  let b := 242
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := QR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p2 := hr 2
  have p3 := p1.mul p2
  have p4 := p0.scale 0x186a0
  have p5 := p4.lift 2
  have p6 := p5.sub p3 (by decide +kernel)
  have p7 := p5.sub p2 (by decide +kernel)
  have p8 := p6.mul p7
  have p9 := QR.atom (x:=t) (s:=s) (b:=b) 51 100 0.51 (by norm_num)
  have p10 := QR.atom (x:=t) (s:=s) (b:=b) 0x3fb 1000 1.019 (by norm_num)
  have p11 := hr 1
  have p12 := p10.mul p11
  have p13 := p9.scale 0xf4240
  have p14 := p13.lift 1
  have p15 := p14.sub p12 (by decide +kernel)
  have p16 := p2.mul p15
  have p17 := hr 3
  have p18 := p16.mul p17
  have p19 := p8.scale 0x5f5e100
  have p20 := p19.lift 1
  have p21 := p20.lift 3
  have p22 := p18.lift 2
  have p23 := p21.add p22 (by decide +kernel)
  have p24 := p7.mul p7
  have p25 := QR.atom (x:=t) (s:=s) (b:=b) 79 100 0.79 (by norm_num)
  have p26 := p25.mul p2
  have p27 := hr 4
  have p28 := p26.mul p27
  have p29 := QR.atom (x:=t) (s:=s) (b:=b) 47 50 0.94 (by norm_num)
  have p30 := p29.mul p2
  have p31 := p30.mul p11
  have p32 := p31.mul p17
  have p33 := p28.scale 0xc350
  have p34 := p33.lift 1
  have p35 := p34.lift 3
  have p36 := p32.lift 4
  have p37 := p35.add p36 (by decide +kernel)
  have p38 := p26.mul p2
  have p39 := QR.atom (x:=t) (s:=s) (b:=b) 17 10 1.7 (by norm_num)
  have p40 := p39.scale 0x2710
  have p41 := p40.lift 1
  have p42 := p41.add p11 (by decide +kernel)
  have p43 := p38.mul p42
  have p44 := p43.mul p17
  have p45 := p37.scale 0x30d40
  have p46 := p45.lift 2
  have p47 := p44.lift 4
  have p48 := p46.add p47 (by decide +kernel)
  have p49 := QR.atom (x:=t) (s:=s) (b:=b) 19 2 9.5 (by norm_num)
  have p50 := p4.lift 4
  have p51 := p50.sub p27 (by decide +kernel)
  have p52 := p49.mul p51
  have p53 := hr 0
  have p54 := p53.mul p51
  have p55 := p52.mul p54
  have p56 := p55.mul p54
  have p57 := p48.scale 0x7d0
  have p58 := p57.lift 0
  have p59 := p58.lift 0
  have p60 := p59.lift 4
  have p61 := p60.lift 4
  have p62 := p56.lift 1
  have p63 := p62.lift 2
  have p64 := p63.lift 2
  have p65 := p64.lift 3
  have p66 := p61.add p65 (by decide +kernel)
  have p67 := QR.atom (x:=t) (s:=s) (b:=b) 0x4cab 0x9c40 0.490675 (by norm_num)
  have p68 := p67.scale 250
  have p69 := p68.lift 2
  have p70 := p26.add p69 (by decide +kernel)
  have p71 := QR.atom (x:=t) (s:=s) (b:=b) 379 250 1.516 (by norm_num)
  have p72 := QR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p73 := p72.scale 0xc350
  have p74 := p73.lift 4
  have p75 := p27.sub p74 (by decide +kernel)
  have p76 := p71.mul p75
  have p77 := p70.scale 5
  have p78 := p77.lift 4
  have p79 := p76.scale 2
  have p80 := p79.lift 2
  have p81 := p78.add p80 (by decide +kernel)
  have p82 := QR.atom (x:=t) (s:=s) (b:=b) 369 25 14.76 (by norm_num)
  have p83 := p75.mul p75
  have p84 := p83.mul p75
  have p85 := p82.mul p84
  have p86 := p81.scale 0x1dcd6500
  have p87 := p86.lift 4
  have p88 := p87.lift 4
  have p89 := p85.lift 2
  have p90 := p88.add p89 (by decide +kernel)
  have p91 := p54.mul p90
  have p92 := p66.scale 25
  have p93 := p92.lift 4
  have p94 := p91.scale 2
  have p95 := p94.lift 0
  have p96 := p95.lift 1
  have p97 := p96.lift 2
  have p98 := p97.lift 3
  have p99 := p93.sub p98 (by decide +kernel)
  have p100 := p24.mul p99
  have p101 := QR.atom (x:=t) (s:=s) (b:=b) 17 20 0.85 (by norm_num)
  have p102 := p101.mul p7
  have p103 := p102.mul p2
  have p104 := p103.mul p2
  have p105 := p17.mul p17
  have p106 := p17.scale 0x186a0
  have p107 := p106.lift 3
  have p108 := p105.sub p107 (by decide +kernel)
  have p109 := p104.mul p108
  have p110 := p100.lift 3
  have p111 := p109.scale 0x5d21dba00
  have p112 := p111.lift 0
  have p113 := p112.lift 0
  have p114 := p113.lift 1
  have p115 := p114.lift 2
  have p116 := p115.lift 4
  have p117 := p116.lift 4
  have p118 := p117.lift 4
  have p119 := p118.lift 4
  have p120 := p110.add p119 (by decide +kernel)
  have p121 := p2.mul p17
  have p122 := p7.scale 0x186a0
  have p123 := p122.lift 3
  have p124 := p123.sub p121 (by decide +kernel)
  have p125 := p124.mul p124
  have p126 := p54.mul p125
  have p127 := p126.scale 0x4c4b40
  have p128 := p127.lift 0
  have p129 := p128.lift 1
  have p130 := p129.lift 2
  have p131 := p130.lift 2
  have p132 := p131.lift 4
  have p133 := p132.lift 4
  have p134 := p133.lift 4
  have p135 := p120.sub p134 (by decide +kernel)
  have p136 := p23.mul p135
  have p137 := p10.mul p6
  have p138 := p4.lift 3
  have p139 := p138.add p17 (by decide +kernel)
  have p140 := p2.mul p139
  have p141 := p27.scale 0x186a0
  have p142 := p141.lift 2
  have p143 := p142.lift 3
  have p144 := p140.lift 4
  have p145 := p143.sub p144 (by decide +kernel)
  have p146 := p7.mul p145
  have p147 := p2.mul p11
  have p148 := p146.lift 1
  have p149 := p147.scale 0x186a0
  have p150 := p149.lift 2
  have p151 := p150.lift 3
  have p152 := p151.lift 4
  have p153 := p148.sub p152 (by decide +kernel)
  have p154 := p2.mul p6
  have p155 := p154.mul p11
  have p156 := p155.mul p139
  have p157 := p153.scale 0x186a0
  have p158 := p156.lift 4
  have p159 := p157.sub p158 (by decide +kernel)
  have p160 := p137.mul p159
  have p161 := p160.mul p159
  have p162 := p161.scale 0x4c4b40
  have p163 := p162.lift 0
  have p164 := p163.lift 0
  have p165 := p164.lift 2
  have p166 := p165.lift 3
  have p167 := p166.lift 4
  have p168 := p167.lift 4
  have p169 := p136.add p168 (by decide +kernel)
  refine p169.yes (m:=0x4ec) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=420) rfl ?_
  refine Grid.next (n:=140) rfl ?_
  refine Grid.next (n:=20) rfl ?_
  refine Grid.next (n:=5) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _
def check6 (B : Block 5) (n : ℕ) :=
  if n=0 then berry60 B else berry61 B && berry62 B
lemma sound6 (u : Fin 5 → ℝ) (B : Block 5) (n : ℕ) (h : Inside 0x186a0 B u)
    (ok : check6 B n = true) : yes field6 (u 2) (u 1) (u 3) (u 4) (u 0*(1-u 4)) := by
  unfold check6 at ok
  split at ok
  · exact Or.inl (berry60_ok u B h ok)
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
  exact Or.inr ⟨berry61_ok u B h a,berry62_ok u B h b⟩
def tree60 : Tree 5 :=
  (Bits.readTree 13 0x4210800028030d40801b0061a80803380927c2c2108000280186a0c20000a0061a830840001400927c61080002800f420801b00124f880338036eeac000140061a8403e800c350404ac01e849406340249f1407bc0186a040880030d406108400014016e3560000a003d08200ce00493e30000500186a18420000a003d082006c00493e300005004f58580002800b049c20000a00186a2006c0030d42025600aae6b084000140030d4400d80061a84019c0124f940acc00c35060030d42003a0061a82000100186a500760030d4503860061a8103b200c350103de0061a85065b00c3505)
lemma checked60 : tree60.run check6 ![(0,0x186a0),(0xb5a4,0xc3b4),(0x1518,0x16fb),(0,0),(0,0x186a0)] = true := by decide +kernel
def tree61 : Tree 5 :=
  (Bits.readTree 13 0x202ab98a00010124f858420000a027ac4b08421000050426034003604ac4a4006701312d58000280aae608064809eb12c000140e7ef1004ac16e36120000a0249f02037c02ab98b0000500c350180000404323960000a0fa3e88000100f4245840001412b12920000a073f789000050124f8180002807a122806482dc6c24000141f47d10000201e848b0800028030d40801b02dc6c200600061a80813880927c2825e84f58824000140e7ef1000020124f8a00bc0b71b0900927c58000281cfde2420000a0061a82006c073f78800c400c35030000502932e4800028149972001880186a0c0001408339d000c40a4cb90017400c3504022401e8494050c0e7ef1005bc0186a04066c0249f140a1816e36100b3c030d4060061a82003a00c350200010030d45007605b8d8400a200c350100ce0061a85047f09eb10404ab00c3505)
lemma checked61 : tree61.run check6 ![(0,0x186a0),(0xb5a4,0xc3b4),(0x1518,0x16fb),(0x186a0,0x124f80),(0,0x186a0)] = true := by decide +kernel
def tree62 : Tree 5 :=
  (Bits.readTree 1 0x100c3505)
lemma checked62 : tree62.run (fun B _ => berry60 B) ![(0,0x186a0),(0xb5a4,0xc3b4),(0x1518,0x16fb),(0x124f80,0x124f80),(0,0x186a0)] = true := by decide +kernel
theorem good6 : Good field6 := by
  refine ⟨by norm_num [field6],by norm_num [field6],by norm_num [field6],by norm_num [field6],
    by norm_num [field6],by norm_num [field6],?_⟩
  intro d h E s x ld ud nh uh ns us nx ux
  obtain ⟨t,⟨nt,ut⟩,ht⟩ := affine_unit (u:=0) (v:=1-s) (y:=x) ⟨nx,ux⟩
  rw [show x=t*(1-s) by linarith only [ht]]
  norm_num [field6] at ld ud nh uh
  constructor
  · intro e ue
    rcases e with rfl|e
    · have ok : Inside 0x186a0 ![(0,0x186a0),(0xb5a4,0xc3b4),(0x1518,0x16fb),(0,0),(0,0x186a0)] ![t,h,d,0,s] := by
        intro i;fin_cases i <;> norm_num <;> constructor <;> linarith only [nt,ut,ld,ud,nh,uh,ns,us]
      exact Tree.good (P:=fun u => yes field6 (u 2) (u 1) (u 3) (u 4) (u 0*(1-u 4)))
        sound6 _ ok checked60
    have ok : Inside 0x186a0 ![(0,0x186a0),(0xb5a4,0xc3b4),(0x1518,0x16fb),(0x186a0,0x124f80),(0,0x186a0)] ![t,h,d,E,s] := by
      intro i;fin_cases i <;> norm_num <;> constructor <;> linarith only [nt,ut,ld,ud,nh,uh,ns,us,e,ue]
    exact Tree.good (P:=fun u => yes field6 (u 2) (u 1) (u 3) (u 4) (u 0*(1-u 4)))
      sound6 _ ok checked61
  have ok : Inside 0x186a0 ![(0,0x186a0),(0xb5a4,0xc3b4),(0x1518,0x16fb),(0x124f80,0x124f80),(0,0x186a0)] ![t,h,d,12,s] := by
    intro i;fin_cases i <;> norm_num <;> constructor <;> linarith only [nt,ut,ld,ud,nh,uh,ns,us]
  exact Tree.good (P:=fun u => 0 ≤ poly field6 (u 2) (u 1) (u 3) (u 4) (u 0*(1-u 4)))
    (f:=fun B _ => berry60 B) (fun u B _ h => berry60_ok u B h) _ ok checked62
end Setting
end
end Cutset.Sage
end Packet617
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Cutset.Sage
open Sharp (Gap)
variable {b h s x y T U E : ℝ} {p : Setting}
def earn (δ b T U E y : ℝ) :=
   gain δ b T U E y + 0.79*δ*y + 0.94*δ*U*E + 0.79*δ*δ*(2+T+U)*E + rebate δ E
structure Scene (p : Setting) (δ b T U h : ℝ) : Prop where
  good : p.Good
  span : Span δ
  nt : 0 ≤ T
  nu : 0 ≤ U
  ut : T+U ≤ p.top
  bl : 0.95+0.09*U ≤ b
  bu : 0.85*b ≤ 1
  eq : b*h = U
  nh : 0 ≤ h
  uh : h ≤ p.high
  ld : p.dmin ≤ δ
  ud : δ ≤ p.dmax
  lh : p.low ≤ h
  lo : p.base ≤ b
namespace Scene
variable (sc : Scene p δ b T U h)
include sc
lemma pb : 0 < b := by linarith only [sc.bl,sc.nu]
lemma tax (ne : 0 ≤ E) :
    (1-2*δ)*loadFee δ T E ≤ p.den δ h E := by
  have t : T ≤ p.top - p.base*h := by
    linarith only [sc.ut,sc.eq,mul_le_mul_of_nonneg_right sc.lo sc.nh]
  unfold loadFee Setting.den
  rw [mul_add,← mul_assoc (1-2*δ) _ E,← mul_assoc (1-2*δ) _ T,
    mul_div_cancel₀ _ sc.span.ps.ne']
  linarith only [mul_le_mul_of_nonneg_right t (mul_nonneg sc.span.pd.le ne)]
lemma offer_eq (E s : ℝ) :
    (1-δ)*offer δ b U E (b*s) = b*(Setting.test δ h E s) := by
  rw [← sc.eq]
  unfold offer Setting.test rate
  have := sc.span.md
  field_simp
  ring
lemma ep : 0 < 1-δ := sc.span.md
lemma credit (ne : 0 ≤ E) (s : ℝ) :
    0 ≤ gain δ b T U E (b*s) := div_nonneg (sq_nonneg _) (sc.span.pos sc.nt ne).le
lemma credit2 (ne : 0 ≤ E) (nt : 0 ≤ Setting.test δ h E s) :
    b*(p.base*(1-2*δ)*Setting.test δ h E s*Setting.test δ h E s) ≤
      p.den δ h E * ((1-δ)^2*gain δ b T U E (b*s)) := by
  have lo := sc.tax ne
  have r := mul_le_mul_of_nonneg_right lo (mul_nonneg (sq_nonneg (1-δ)) (sc.credit ne s))
  have nh : 0 ≤ offer δ b U E (b*s) :=
    nonneg_of_mul_nonneg_right ((mul_nonneg sc.pb.le nt).trans_eq (sc.offer_eq E s).symm) sc.ep
  apply le_trans _ r
  unfold gain
  rw [max_eq_right nh]
  have e := congrArg (fun z => z^2) (sc.offer_eq E s)
  have u := div_mul_cancel₀ ((offer δ b U E (b*s))^2) (sc.span.pos sc.nt ne).ne'
  linarith only [mul_le_mul_of_nonneg_right sc.lo (mul_nonneg
    (mul_nonneg sc.pb.le sc.span.ps.le) (sq_nonneg (Setting.test δ h E s))),
    congrArg (fun z => (1-2*δ)*z) e,congrArg (fun z => (1-2*δ)*(1-δ)^2*z) u]
lemma convex (e : E=0 ∨ 1 ≤ E) :
    b*(0.85*(1-δ)*(rate δ)^2*(cut E*cut E-cut E)) ≤ rebate δ E := by
  have z : 0 ≤ cut E*cut E-cut E ∧ cut E*cut E-cut E ≤ 2*cut E*E-cut E^2-E := by
    unfold cut
    rcases e with rfl|e
    · norm_num
    rcases le_total E 12 with u|u
    · rw [min_eq_left u]
      constructor <;> nlinarith only [e]
    rw [min_eq_right u]
    constructor <;> linarith only [u]
  unfold rebate
  have n := mul_nonneg sc.ep.le (sq_nonneg (rate δ))
  linarith only [mul_le_mul_of_nonneg_left z.2 n,
    mul_le_mul_of_nonneg_right sc.bu (mul_nonneg n z.1)]
def baseCost (δ h E s : ℝ) :=
  0.79*δ*s + 0.94*δ*h*cut E + 0.79*δ*δ*(1.7+h)*cut E +
    0.85*(1-δ)*(rate δ)^2*(cut E*cut E-cut E)
lemma budget (e : E=0 ∨ 1 ≤ E) (s : ℝ) :
    b*baseCost δ h E s + gain δ b T U E (b*s) ≤ earn δ b T U E (b*s) := by
  have ne : 0 ≤ E := by rcases e with e|e <;> linarith only [e]
  have ce : cut E ≤ E := min_le_left ..
  have q : b*(1.7+h)*cut E ≤ (2+T+U)*E :=
    (mul_le_mul_of_nonneg_left ce (mul_nonneg sc.pb.le
      (by linarith only [sc.nh]))).trans
        (mul_le_mul_of_nonneg_right (by linarith only [sc.eq,sc.bu,sc.nt]) ne)
  have r := mul_le_mul_of_nonneg_left ce (mul_nonneg sc.span.pd.le sc.nu)
  unfold earn baseCost
  linarith only [sc.convex e,r,mul_le_mul_of_nonneg_left q (sq_nonneg δ),
    congrArg (fun u => δ*u*cut E) sc.eq]
lemma convert (E s x : ℝ) :
    p.poly δ h (cut E) s x =
      (1-δ)^2*(baseCost δ h E s+p.k*(1-s)*x*x-x*((part δ E)^2+0.79*δ+p.bend s)) := by
  have u : (1-δ)*part δ E = 1-δ-δ*cut E := by
    unfold part
    linarith only [congrArg (fun z => z*cut E) sc.span.rs]
  unfold Setting.poly baseCost Setting.bend
  linarith only [congrArg (fun z => x*z^2) u,
    congrArg (fun z => (1-δ)*(cut E*cut E-cut E)*z^2) sc.span.rs]
lemma payment (e : E=0 ∨ 1 ≤ E) (ns : 0 ≤ s) (us : s ≤ 1) (nx : 0 ≤ x) (ux : x ≤ 1-s) :
    0 ≤ b*p.poly δ h (cut E) s x+(1-δ)^2*gain δ b T U E (b*s) := by
  have ne : 0 ≤ E := by rcases e with e|e <;> linarith only [e]
  have use := sc.good.2.2.2.2.2.2 δ h E s x sc.ld sc.ud sc.lh sc.uh ns us nx ux
  rcases le_total E 12 with k|k
  · rw [cut,min_eq_left k]
    rcases use.1 e k with a|⟨u,v⟩
    · exact add_nonneg (mul_nonneg sc.pb.le a) (mul_nonneg (sq_nonneg _) (sc.credit ne s))
    have pos := lt_of_lt_of_le (mul_pos sc.span.ps (sc.span.pos sc.nt ne)) (sc.tax ne)
    apply nonneg_of_mul_nonneg_right _ pos
    linarith only [mul_nonneg sc.pb.le v,sc.credit2 ne u]
  rw [cut,min_eq_right k]
  exact add_nonneg (mul_nonneg sc.pb.le use.2) (mul_nonneg (sq_nonneg _) (sc.credit ne s))
lemma total (e : E=0 ∨ 1 ≤ E) (ns : 0 ≤ s) (us : s ≤ 1) (nx : 0 ≤ x) (ux : x ≤ 1-s) :
    (b*x)*((part δ E)^2+0.79*δ+p.bend s) ≤ earn δ b T U E (b*s)+b*p.k*(1-s)*x*x := by
  have r := sc.payment e ns us nx ux
  rw [sc.convert] at r
  apply le_of_mul_le_mul_left _ (pow_pos sc.ep 2)
  linarith only [r,mul_le_mul_of_nonneg_left (sc.budget e s) (sq_nonneg (1-δ))]
lemma vertex (e : E=0 ∨ 1 ≤ E) (ny : 0 ≤ y) (px : 0 < x) (ux : x ≤ b-y) :
    (part δ E)^2+0.79*δ+p.bend (y/b) ≤ earn δ b T U E y/x + p.k/b^2*x*(b-y) := by
  have pb := sc.pb
  have t := sc.total e (div_nonneg ny pb.le) ((div_le_one pb).mpr (by linarith only [px,ux]))
    (div_nonneg px.le pb.le) (by rw [← div_self pb.ne', ← sub_div];exact div_le_div_of_nonneg_right ux pb.le)
  rw [mul_div_cancel₀ _ pb.ne',mul_div_cancel₀ _ pb.ne'] at t
  rw [← sub_le_iff_le_add,le_div_iff₀ px]
  rw [← sub_le_iff_le_add] at t
  refine (le_of_eq ?_).trans t
  have h1 : 1 - y / b = (b - y) / b := by rw [sub_div, div_self pb.ne']
  have h2 : b * p.k * ((b - y) / b) * (x / b) * (x / b) = p.k / b ^ 2 * x * (b - y) * x := by
    have h3 : b * ((b - y) / b) = b - y := mul_div_cancel₀ _ pb.ne'
    calc b * p.k * ((b - y) / b) * (x / b) * (x / b)
        = p.k * (b * ((b - y) / b)) * (x * x) / (b * b) := by ring
      _ = p.k * (b - y) * (x * x) / b ^ 2 := by rw [h3, pow_two]
      _ = p.k / b ^ 2 * x * (b - y) * x := by ring
  rw [h1, h2]
  ring
lemma bends {u v : ℝ} (t : b ≤ u+v) :
    p.k*p.r ≤ p.bend (u/b) + p.bend (v/b) := by
  have r : 1 ≤ u/b + v/b := by rw [← add_div];exact (one_le_div sc.pb).mpr t
  have c (x y : ℝ) (n : 1 ≤ x+y) : 0 ≤ (x-0.5)^3+(y-0.5)^3 := by
    have l : 0 ≤ (x-0.5)^2-(x-0.5)*(y-0.5)+(y-0.5)^2 := by
      linarith only [sq_nonneg (x-0.5),sq_nonneg (y-0.5),sq_nonneg (x-y)]
    linarith only [mul_nonneg (sub_nonneg.mpr n) l]
  unfold Setting.bend
  linarith only [sc.good.2.2.2.1,
    mul_nonneg sc.good.2.1.le (sub_nonneg.mpr r),
    mul_nonneg sc.good.2.2.1.le (c _ _ r)]
lemma posEarn (e : E=0 ∨ 1 ≤ E) (ny : 0 ≤ y) : 0 ≤ earn δ b T U E y := by
  have ne : 0 ≤ E := by rcases e with e|e <;> linarith only [e]
  have pd := sc.span.pd
  have nt := sc.nt
  have nu := sc.nu
  have u := sc.span.pos nt ne
  have v := sc.span.rich e
  unfold earn gain
  positivity
lemma edge {a : ℝ} (d : Best G X A B w) (sm : Side A w l δ a T)
    (bm : (∑ i ∈ B,w i) = b)
    (loc : Local G A B w (p.r*b^2)) {i j : V} (hi : i ∈ A) (hj : j ∈ A)
    (n : ¬ G.link i j) :
    2*(part δ (l i-1)*part δ (l j-1)+0.79*δ) ≤
      earn δ b T U (l i-1) (load G B w i)/holes G A w i +
      earn δ b T U (l j-1) (load G B w j)/holes G A w j := by
  have v (i : V) (hi : i ∈ A) (px : 0 < holes G A w i) :
      (part δ (l i-1))^2+0.79*δ+p.bend (load G B w i/b) ≤
        earn δ b T U (l i-1) (load G B w i)/holes G A w i +
        p.k/b^2*holes G A w i*holes G B w i := by
    rw [show holes G B w i = b-load G B w i by linarith only [bm,holes_add G B w i]]
    exact sc.vertex (sm.height hi) (d.nn i) px (by linarith only [d.swap hi,holes_add G B w i,bm])
  have e := sc.bends (bm ▸ d.joint hi hj n : b ≤ load G B w i + load G B w j)
  have z := mul_le_mul_of_nonneg_left (loc _ hi _ hj n) (div_nonneg sc.good.1.le (sq_nonneg b))
  have u : p.k/b^2*(p.r*b^2) = p.k*p.r := by have := sc.pb;field_simp
  rw [u] at z
  linarith only [v i hi (miss_pos sm.pw hj n),
    v j hj (miss_pos sm.pw hi (fun t => n (G.sym t))),e,z,
    sq_nonneg (part δ (l i-1)-part δ (l j-1))]
lemma sector {a : ℝ} (d : Best G X A B w) (sm : Side A w l δ a T)
    (bm : (∑ i ∈ B,w i) = b)
    (loc : Local G A B w (p.r*b^2)) :
    gap G A A (down w l δ) + 0.79*δ*gap G A A w ≤ reward G A B w l δ b T U +
      0.79*δ*rect G A B w w + 0.94*δ*U*T + 0.79*δ*δ*(2+T+U)*T + discount A w l δ := by
  let f := fun i => earn δ b T U (l i-1) (load G B w i)
  let u := fun i => part δ (l i-1)
  have nf : Nonneg A f := fun i hi => sc.posEarn (sm.height hi) (d.nn i)
  have y := pair_bound (G:=G) sm.pw nf (F:=fun i j => u i * u j + 0.79*δ)
    (fun _ hi _ hj n => sc.edge d sm bm loc hi hj n)
  rw [pairSum_of_gap] at y
  refine y.trans (le_of_eq ?_)
  rw [rect_load,show 0.94*δ*U*T = 0.94*δ*U*lengthCost A w l by rw [sm.len],
    show 0.79*δ*δ*(2+T+U)*T = 0.79*δ*δ*(2+T+U)*lengthCost A w l by rw [sm.len]]
  simp only [reward,discount,lengthCost,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun i hi => by unfold f earn;ring
end Scene
variable {a Q m : ℝ}
lemma Frame.sector (d : Frame G X A B w) (s : Side A w l δ a T) (t : Side B w l δ b U)
    (pal : Pal G X w l δ) (e : Envelope δ (a+b-2) (T+U) Q) (nq : 0 ≤ Q)
    (um : a+b ≤ 2.117) (eq : sq G X w = Q+(a+b)) :
    gap G A A (down w l δ) + 0.79*δ*gap G A A w ≤ reward G A B w l δ b T U +
      0.79*δ*rect G A B w w + 0.94*δ*U*T + 0.79*δ*δ*(2+T+U)*T + discount A w l δ := by
  have l := d.minimum s t pal e nq
  have r := d.flip.minimum t s pal (Q:=Q) (by rw [add_comm b a, add_comm U T];exact e) nq
  have pb : 0 < b := by linarith only [l,t.nt]
  have bu : 0.85*b ≤ 1 := by linarith only [s.nt,r,um]
  have y := mul_div_cancel₀ U pb.ne'
  have z := div_nonneg t.nt pb.le
  have wX : (∑ i ∈ X,w i) = a+b := by rw [← d.sum,s.mass,t.mass]
  have g : gap G X X w + sq G X w = (a+b)*(a+b) := by
    rw [← wX];exact gap_id G X X w
  have pm : (∑ i ∈ X,w i) ≤ 2.117 := wX.trans_le um
  have bl : 0.95 ≤ b := by linarith only [l,t.nt]
  rcases le_total 0.536 (T+U) with k|k
  · have h : U/b ≤ 0.664 := (div_le_iff₀ pb).mpr (by linarith only [e.ut,s.nt,l])
    have v : Scene field0 δ b T U (U/b) :=
      ⟨Setting.good0,s.span,s.nt,t.nt,e.ut,l,bu,y,z,h,e.ld,e.ud,z,bl⟩
    apply v.sector d.toBest s t.mass
    rw [← t.mass]
    apply d.high
    rw [wX]
    linarith only [e.high k,g,eq]
  rcases le_total (U/b) 0.3 with h|h
  · have v : Scene field1 δ b T U (U/b) :=
      ⟨Setting.good1,s.span,s.nt,t.nt,k,l,bu,y,z,h,e.ld,e.ud,z,bl⟩
    exact v.sector d.toBest s t.mass (by rw [← t.mass];exact d.plain)
  have v0 : U/b ≤ 0.537 := (div_le_iff₀ pb).mpr (by linarith only [k,s.nt,l])
  rcases le_total δ 0.054 with u|u
  · have bn : 0.975 ≤ b := by linarith only [l,(le_div_iff₀ pb).mp h]
    have v : Scene field2 δ b T U (U/b) :=
      ⟨Setting.good2,s.span,s.nt,t.nt,k,l,bu,y,z,v0,e.ld,u,h,bn⟩
    apply v.sector d.toBest s t.mass
    rw [← t.mass]
    apply d.low
    rw [wX]
    linarith only [e.low u,g,eq]
  have grow := d.grow s t pal e nq u
  have b1 := floor1 pb grow h
  rcases le_total 0.51 (T+U) with x|x
  · have v : Scene field3 δ b T U (U/b) :=
      ⟨Setting.good3,s.span,s.nt,t.nt,k,l,bu,y,z,v0,u,e.ud,h,b1⟩
    apply v.sector d.toBest s t.mass
    rw [← t.mass]
    apply d.mid
    rw [wX]
    linarith only [e.mid u x,g,eq]
  rcases le_total (U/b) 0.41 with q|q
  · have v : Scene field4 δ b T U (U/b) :=
      ⟨Setting.good4,s.span,s.nt,t.nt,x,l,bu,y,z,q,u,e.ud,h,b1⟩
    exact v.sector d.toBest s t.mass (by rw [← t.mass];exact d.plain)
  rcases le_total (U/b) 0.465 with j|j
  · have b2 := floor2 pb grow q
    have v : Scene field5 δ b T U (U/b) :=
      ⟨Setting.good5,s.span,s.nt,t.nt,x,l,bu,y,z,j,u,e.ud,q,b2⟩
    apply v.sector d.toBest s t.mass
    rw [← t.mass]
    exact d.large (by rw [t.mass];exact b2) pm
  have b3 := floor3 pb grow j
  have ub : U/b ≤ 0.501 := (div_le_iff₀ pb).mpr (by linarith only [x,s.nt,b3])
  have v : Scene field6 δ b T U (U/b) :=
    ⟨Setting.good6,s.span,s.nt,t.nt,x,l,bu,y,z,ub,u,e.ud,j,b3⟩
  apply v.sector d.toBest s t.mass
  rw [← t.mass]
  exact d.huge (by rw [t.mass];exact b3) pm
lemma Frame.combine (d : Frame G X A B w) (s : Side A w l δ a T) (t : Side B w l δ b U)
    (pal : Pal G X w l δ) (e : Envelope δ (a+b-2) (T+U) Q) (nq : 0 ≤ Q)
    (um : a+b ≤ 2.117) (eq : sq G X w = Q+(a+b)) :
    a+b-2 ≤ δ*phi δ (T+U) Q := by
  have sa := d.sector s t pal e nq um eq
  have sb := d.flip.sector t s pal (Q:=Q)
    (by rw [add_comm b a,add_comm U T];exact e) nq
    (by rw [add_comm];exact um) (by rw [add_comm b a];exact eq)
  rw [rect_sym G B A] at sb
  have ca := s.award d.toSplit t (d.cap.mono d.left) pal
  have cb := t.award d.toSplit.flip s (d.cap.mono d.right) pal
  have g : 2*rect G A B w w - gap G A A w - gap G B B w ≤ Q - (a+b-2) := by
    have aa := gap_id G A A w
    have bb := gap_id G B B w
    rw [s.mass] at aa
    rw [t.mass] at bb
    rw [d.sq] at eq
    unfold sq at eq
    linarith only [aa,bb,eq,sq_nonneg (a-1),sq_nonneg (b-1)]
  unfold psi at ca cb
  unfold phi
  have r : 0.94 ≤ 1-δ := by linarith only [e.ud]
  have pt := mul_nonneg e.pd.le (mul_nonneg s.nt t.nt)
  have u : 0 ≤ T+U := add_nonneg s.nt t.nt
  apply le_of_mul_le_mul_left _ (show 0 < 1-0.21*δ by linarith only [e.ud])
  linarith only [sa,sb,ca,cb,mul_le_mul_of_nonneg_left g e.pd.le,
    mul_le_mul_of_nonneg_right r pt,
    mul_nonneg (show 0 ≤ 0.01-0.168*δ by linarith only [e.ud]) (mul_nonneg e.pd.le nq),
    mul_nonneg (pow_nonneg e.pd.le 3) u]
theorem two (sys : System G X w l δ 2) (g : Gap X l)
    (d : Span δ) (mass : (∑ i ∈ X,w i) = m) (qm : sq G X w - m = Q)
    (len : lengthCost X w l = T) (lm : 2 ≤ m) (um : m ≤ 2.117)
    (top : Q + 1.53*T ≤ 1.026) (ut : T ≤ 0.67) :
    m-2 ≤ δ*phi δ T Q := by
  by_contra! no
  have nt : 0 ≤ T := len ▸ len_nonneg sys.pos.nn g.lower
  have nq : 0 ≤ Q := by
    have a := sys.cap.lower sys.pos.nn
    rw [mass] at a
    norm_num at a
    linarith only [a,qm,lm,sq_nonneg (m-2)]
  have pal := sys.pal w sys.pos.nn
  have norm : normCost X w w = m := by
    rw [← mass]
    refine sum_congr rfl fun i hi => ?_
    have := sys.pos i hi
    field_simp
  rw [norm,length_eq,len,mass] at pal
  have h : Envelope δ (m-2) T Q :=
    ⟨d.ld,d.ud,sub_nonneg.mpr lm,nt,ut,top,by linarith only [pal,qm],no.le⟩
  obtain ⟨A,B,best⟩ := choose sys.pos sys.cap
  have frame : Frame G X A B w := by
    refine ⟨best,by linarith only [mass,lm],?_⟩
    rw [mass]
    have z : gap G X X w + sq G X w = m*m := by rw [← mass];exact gap_id G X X w
    linarith only [h.lower,z,qm]
  have ml := (best.sum w).trans mass
  have ul : lengthCost A w l + lengthCost B w l = T :=
    (best.sum (fun i => w i*(l i-1))).trans len
  apply no.not_ge
  rw [← ml,← ul]
  exact frame.combine ⟨d,sys.pos.mono best.left,g.mono best.left,rfl,rfl⟩
    ⟨d,sys.pos.mono best.right,g.mono best.right,rfl,rfl⟩ sys.pal
    (by rw [ml,ul];exact h) nq (ml.trans_le um) (by linarith only [ml,qm])
end Cutset.Sage
end
end Packet617
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Forest
open Arcs
open Cutset (Span)
open Glacier (cut_weights value)
variable {Q T Q' T' z m H M M' : ℝ}
def fare (a : ℕ) : ℝ :=
  if a ≤ 1 then 0 else if a = 2 then 0.8 else if a = 3 then 1.08 else 1.27
def quad (a : ℕ) : ℝ :=
  if a ≤ 2 then 0 else if a = 3 then 0.22 else 0.454
def tilt (a : ℕ) : ℝ :=
  if a ≤ 2 then 0 else if a = 3 then 0.865 else 0.89
def unit (a : ℕ) (Q T : ℝ) : ℝ := fare a+quad a*Q+tilt a*T
def phi (a : ℕ) (δ Q T : ℝ) : ℝ :=
  unit a Q T * Q + (2+1.04*δ+T)*T
lemma prices (a : ℕ) :
    0 ≤ fare a ∧ fare a ≤ 1.27 ∧ 0 ≤ quad a ∧ quad a ≤ 0.454 ∧
    0 ≤ tilt a ∧ tilt a ≤ 1.06 := by
  by_cases h : a ≤ 4
  · interval_cases a <;> norm_num [fare,quad,tilt]
  norm_num [fare,quad,tilt,show ¬a ≤ 2 by omega,show ¬a ≤ 1 by omega,
    show a ≠ 2 by omega,show a ≠ 3 by omega,show a ≠ 4 by omega]
lemma unit_nn (a : ℕ) (nq : 0 ≤ Q) (nt : 0 ≤ T) : 0 ≤ unit a Q T :=
  add_nonneg (add_nonneg (prices a).1 (mul_nonneg (prices a).2.2.1 nq))
    (mul_nonneg (prices a).2.2.2.2.1 nt)
lemma cap (d : Span δ) (a : ℕ) (nq : 0 ≤ Q) (nt : 0 ≤ T) (top : Q+1.53*T ≤ 1.026) :
    phi a δ Q T ≤ 1.85 := by
  have u : unit a Q T ≤ 1.27+0.454*Q+1.06*T := by
    obtain ⟨_,i,_,j,_,k⟩ := prices a
    unfold unit
    linarith only [i,mul_le_mul_of_nonneg_right j nq,mul_le_mul_of_nonneg_right k nt]
  unfold phi
  linarith only [mul_le_mul_of_nonneg_right u nq,mul_le_mul_of_nonneg_right d.ud nt,
    mul_nonneg nq nt,mul_le_mul_of_nonneg_left top
      (show 0 ≤ 0.454*Q+0.656*T by positivity),sq_nonneg T,top,nq,nt]
def Safe (G : Web V) (X : Finset V) (w l : V → ℝ) (δ : ℝ) (a : ℕ) :=
  value G X w a+1.53*lengthCost X w l ≤ 1.026 ∧
    value G X w a+2.53*δ ≤ 1.026
def Target (G : Web V) (X : Finset V) (w l : V → ℝ) (δ : ℝ) (a : ℕ) :=
  (∑ i ∈ X,w i)-(a:ℝ) ≤ δ*phi a δ (value G X w a) (lengthCost X w l)
def Holds (δ : ℝ) (b : ℕ) := ∀ {U : Type} [Fintype U] {N : Web U}
    {Y : Finset U} {v t : U → ℝ}, System N Y v t δ b → Box N Y v t δ →
      Sharp.Gap Y t → Iris.Bound N Y v t δ → 0 < b →
      (b:ℝ) ≤ ∑ i ∈ Y, v i → Safe N Y v t δ b → Target N Y v t δ b
lemma unroll (G : Web V) (X : Finset V) (w : V → ℝ) (a : ℕ) :
    value G X w a = sq G X w - ∑ i ∈ X,w i := by
  unfold value energy
  ring
lemma core_nn (h : System G X w l δ a) (pa : 0 < a)
    (ge : (a:ℝ) ≤ ∑ i ∈ X, w i) : 0 ≤ value G X w a :=
  add_nonneg (h.energy_nn pa) (sub_nonneg.mpr ge)
lemma reduce (h : System G X w l δ a) (pa : 0 < a) (d : Span δ)
    (box : Box G X w l δ) (ir : Iris.Bound G X w l δ) (ok : Safe G X w l δ a)
    (ge : (a:ℝ) ≤ ∑ i ∈ X, w i)
    (bound : ∀ v, System G X v l δ a → Box G X v l δ → Iris.Bound G X v l δ → Safe G X v l δ a →
      (a:ℝ) ≤ ∑ i ∈ X, v i → (∑ i ∈ X, v i) ≤ (a:ℝ)+1.98*δ → Target G X v l δ a) :
    Target G X w l δ a := by
  have pd := d.pd
  rcases le_or_gt (∑ i ∈ X,w i) ((a:ℝ)+1.98*δ) with sm|lg
  · exact bound _ h box ir ok ge sm
  obtain ⟨v,t,b,e,y,u,sm⟩ := cut_weights h pa box (by linarith only [d.ud])
    (le_add_of_nonneg_right (by positivity)) lg.le
  have s : Safe G X v l δ a := by
    unfold Safe value at *
    constructor <;> linarith only [ok.1,ok.2,y,u,lg,e]
  have ge' : (a:ℝ) ≤ ∑ i ∈ X, v i := by linarith only [e,pd]
  have z := bound _ t b (ir.shrink (Subset.refl _) sm) s ge' e.le
  have c := cap d a (core_nn t pa ge') (len_nonneg t.pos.nn t.len) s.1
  unfold Target at z
  linarith only [e,z,pd,mul_le_mul_of_nonneg_left c pd.le]
lemma first (h : System G X w l δ 1) (gap : Sharp.Gap X l) (d : Span δ) :
    Target G X w l δ 1 := by
  have j := Sharp.last h gap d.pd.le (by linarith only [d.ud] : δ ≤ 0.06) rfl
  simpa [Target,phi,unit,fare,quad,tilt] using sub_le_iff_le_add.mpr
    (by linarith only [j] : (∑ i ∈ X,w i) ≤
      δ*((2+1.04*δ+lengthCost X w l)*lengthCost X w l)+1)
lemma second (h : System G X w l δ 2) (gap : Sharp.Gap X l) (d : Span δ)
    (ge : ((2:ℕ):ℝ) ≤ ∑ i ∈ X,w i) (up : (∑ i ∈ X,w i) ≤ ((2:ℕ):ℝ)+1.98*δ)
    (s : Safe G X w l δ 2) : Target G X w l δ 2 := by
  by_contra bad
  have gm := core_nn h (by decide) ge
  have top := s.1
  have t : lengthCost X w l ≤ 0.67 := by
    by_contra! t
    have nt := len_nonneg h.pos.nn h.len
    have j := h.energy_nn (by decide : 0 < 2)
    have lo : 1 ≤ phi 2 δ (value G X w 2) (lengthCost X w l) := by
      unfold phi
      linarith only [mul_nonneg (unit_nn 2 gm nt) gm,mul_nonneg d.pd.le nt,
        sq_nonneg (lengthCost X w l),t]
    have m := lt_of_not_ge (show ¬(∑ i ∈ X,w i)-((2:ℕ):ℝ) ≤
      δ * phi 2 δ (value G X w 2) (lengthCost X w l) from bad)
    have le : δ ≤ value G X w 2 := by
      unfold value at *
      linarith only [j,m,mul_le_mul_of_nonneg_left lo d.pd.le]
    linarith only [le,d.ld,top,t]
  push_cast at ge up
  have h₂ := Cutset.Sage.two h gap d rfl (unroll G X w 2).symm rfl ge
    (by linarith only [up,d.ud]) top t
  apply bad
  unfold Target
  push_cast
  unfold Cutset.Sage.phi at h₂
  rw [show phi 2 δ (value G X w 2) (lengthCost X w l)=
    (2+1.04*δ+lengthCost X w l)*lengthCost X w l+0.8*value G X w 2 by
     simp only [phi,unit,fare,quad,tilt];norm_num;ring]
  exact h₂
end Forest
end
end Packet617
end Bounty


private lemma forest_holds_to_prop {δ : ℝ} {b : ℕ} (h : Bounty.Packet617.Forest.Holds δ b) :
    0 < b → ∀ {U : Type} [Fintype U] (a : U → U → Prop) [DecidableRel a] (Y : Finset U) (v t : U → ℝ),
      let q := fun f : U → ℝ => ∑ i ∈ Y, ∑ j ∈ Y, f i * f j * if a i j then 1 else 0
      let g := fun f : U → ℝ => ∑ i ∈ Y, t i * f i
      (∀ x, a x x) → (∀ x y, a x y → a y x) → (∀ i ∈ Y, 0 < v i) → (∀ i ∈ Y, 1 ≤ t i) →
      (∀ I ⊆ Y, (∀ x ∈ I, ∀ y ∈ I, x ≠ y → ¬a x y) → I.card ≤ b) →
      (∀ f, (∀ i ∈ Y, 0 ≤ f i) → q f ≤ (1 - δ) * (∑ i ∈ Y, f i ^ 2 / v i) + δ * g f ^ 2) →
      (∀ f, (∀ i ∈ Y, 0 ≤ f i) → (∀ i ∈ Y, f i ≤ v i) → q f ≤ g f ^ 2 - 2 * (1 - δ) * (g f - 1)) →
      (∀ i ∈ Y, t i = 1 ∨ 2 ≤ t i) →
      (∀ C ⊆ Y, (∀ x ∈ C, ∀ y ∈ C, a x y) → ∑ i ∈ C, v i * max 0 (2 - t i) ≤ 1 - δ) →
      let m := ∑ i ∈ Y, v i
      let T := ∑ i ∈ Y, v i * (t i - 1)
      let E := q v - m
      (b : ℝ) ≤ m → E + 1.53 * T ≤ 1.026 → E + 2.53 * δ ≤ 1.026 →
      let u := if b ≤ 1 then 0 else if b = 2 then 0.8 else if b = 3 then 1.08 + 0.22 * E + 0.865 * T else 1.27 + 0.454 * E + 0.89 * T
      m - b ≤ δ * (u * E + (2 + 1.04 * δ + T) * T) := by
  intro pb U _ a _ Y v t q g hdiag hsym hpos hlen hcap hpal hbox hgap hiris m T E hbm hE1 hE2 u
  let G : Bounty.Packet617.Web U := ⟨a, hdiag, fun hxy => hsym _ _ hxy⟩
  have hsq : ∀ f : U → ℝ, Bounty.Packet617.sq G Y f = q f := fun f => by
    simp only [Bounty.Packet617.sq, Bounty.Packet617.rect, Bounty.Packet617.Web.hit, G, q]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> rfl
  have hval : Bounty.Packet617.Glacier.value G Y v b = E := by
    simp only [Bounty.Packet617.Glacier.value, Bounty.Packet617.energy, hsq, E, m]; ring
  have hsys : Bounty.Packet617.System G Y v t δ b :=
    ⟨hpos, hlen, hcap, fun f hf => by simpa only [hsq, Bounty.Packet617.normCost, g] using hpal f hf⟩
  have hbx : Bounty.Packet617.Box G Y v t δ :=
    fun f hf hle => by simpa only [hsq, g] using hbox f hf hle
  have hir : Bounty.Packet617.Iris.Bound G Y v t δ :=
    fun C hC hcl => hiris C hC hcl
  have hsf : Bounty.Packet617.Forest.Safe G Y v t δ b :=
    ⟨by simpa only [hval, Bounty.Packet617.lengthCost] using hE1,
     by simpa only [hval] using hE2⟩
  have res := h hsys hbx hgap hir pb hbm hsf
  have hu : Bounty.Packet617.Forest.unit b E (∑ i ∈ Y, v i * (t i - 1)) = u := by
    unfold Bounty.Packet617.Forest.unit Bounty.Packet617.Forest.fare
      Bounty.Packet617.Forest.quad Bounty.Packet617.Forest.tilt
    dsimp only [u, T]
    by_cases h1 : b ≤ 1
    · have h2 : b ≤ 2 := by omega
      simp [h1, h2]
    · by_cases h2 : b = 2
      · subst h2; simp
      · have h2' : ¬ b ≤ 2 := by omega
        by_cases h3 : b = 3
        · subst h3; simp
        · simp [h1, h2, h2', h3]
  simpa only [Bounty.Packet617.Forest.Target, Bounty.Packet617.Forest.phi,
    Bounty.Packet617.lengthCost, hval, hu] using res

private lemma prop_to_forest_holds {δ : ℝ} {b : ℕ}
    (hp : 0 < b → ∀ {U : Type} [Fintype U] (a : U → U → Prop) [DecidableRel a] (Y : Finset U) (v t : U → ℝ),
      let q := fun f : U → ℝ => ∑ i ∈ Y, ∑ j ∈ Y, f i * f j * if a i j then 1 else 0
      let g := fun f : U → ℝ => ∑ i ∈ Y, t i * f i
      (∀ x, a x x) → (∀ x y, a x y → a y x) → (∀ i ∈ Y, 0 < v i) → (∀ i ∈ Y, 1 ≤ t i) →
      (∀ I ⊆ Y, (∀ x ∈ I, ∀ y ∈ I, x ≠ y → ¬a x y) → I.card ≤ b) →
      (∀ f, (∀ i ∈ Y, 0 ≤ f i) → q f ≤ (1 - δ) * (∑ i ∈ Y, f i ^ 2 / v i) + δ * g f ^ 2) →
      (∀ f, (∀ i ∈ Y, 0 ≤ f i) → (∀ i ∈ Y, f i ≤ v i) → q f ≤ g f ^ 2 - 2 * (1 - δ) * (g f - 1)) →
      (∀ i ∈ Y, t i = 1 ∨ 2 ≤ t i) →
      (∀ C ⊆ Y, (∀ x ∈ C, ∀ y ∈ C, a x y) → ∑ i ∈ C, v i * max 0 (2 - t i) ≤ 1 - δ) →
      let m := ∑ i ∈ Y, v i
      let T := ∑ i ∈ Y, v i * (t i - 1)
      let E := q v - m
      (b : ℝ) ≤ m → E + 1.53 * T ≤ 1.026 → E + 2.53 * δ ≤ 1.026 →
      let u := if b ≤ 1 then 0 else if b = 2 then 0.8 else if b = 3 then 1.08 + 0.22 * E + 0.865 * T else 1.27 + 0.454 * E + 0.89 * T
      m - b ≤ δ * (u * E + (2 + 1.04 * δ + T) * T)) :
    Bounty.Packet617.Forest.Holds δ b := by
  intro U _ G Y v t hsys hbx hgap hir pb hbm hsf
  classical
  have hsq : ∀ f : U → ℝ, Bounty.Packet617.sq G Y f = ∑ i ∈ Y, ∑ j ∈ Y, f i * f j * if G.link i j then 1 else 0 :=
    fun f => by simp only [Bounty.Packet617.sq, Bounty.Packet617.rect, Bounty.Packet617.Web.hit]
  have hval : Bounty.Packet617.Glacier.value G Y v b =
      (∑ i ∈ Y, ∑ j ∈ Y, v i * v j * if G.link i j then 1 else 0) - (∑ i ∈ Y, v i) := by
    simp only [Bounty.Packet617.Glacier.value, Bounty.Packet617.energy, hsq]; ring
  have hE1 : (∑ i ∈ Y, ∑ j ∈ Y, v i * v j * if G.link i j then 1 else 0) - (∑ i ∈ Y, v i) +
      1.53 * (∑ i ∈ Y, v i * (t i - 1)) ≤ 1.026 := by
    simpa only [hval, Bounty.Packet617.lengthCost] using hsf.1
  have hE2 : (∑ i ∈ Y, ∑ j ∈ Y, v i * v j * if G.link i j then 1 else 0) - (∑ i ∈ Y, v i) +
      2.53 * δ ≤ 1.026 := by
    simpa only [hval] using hsf.2
  have res := hp pb G.link Y v t G.diag (fun _ _ h => G.sym h) hsys.pos hsys.len hsys.cap
    (fun f hf => by simpa only [hsq, Bounty.Packet617.normCost] using hsys.pal f hf)
    (fun f hf hle => by simpa only [hsq] using hbx f hf hle)
    hgap (fun C hC hcl => hir C hC hcl) hbm hE1 hE2
  have hu : Bounty.Packet617.Forest.unit b
      ((∑ i ∈ Y, ∑ j ∈ Y, v i * v j * if G.link i j then 1 else 0) - (∑ i ∈ Y, v i))
      (∑ i ∈ Y, v i * (t i - 1)) =
      if b ≤ 1 then 0 else if b = 2 then 0.8 else if b = 3 then
        1.08 + 0.22 * ((∑ i ∈ Y, ∑ j ∈ Y, v i * v j * if G.link i j then 1 else 0) - (∑ i ∈ Y, v i)) +
          0.865 * (∑ i ∈ Y, v i * (t i - 1))
      else 1.27 + 0.454 * ((∑ i ∈ Y, ∑ j ∈ Y, v i * v j * if G.link i j then 1 else 0) - (∑ i ∈ Y, v i)) +
        0.89 * (∑ i ∈ Y, v i * (t i - 1)) := by
    unfold Bounty.Packet617.Forest.unit Bounty.Packet617.Forest.fare
      Bounty.Packet617.Forest.quad Bounty.Packet617.Forest.tilt
    by_cases h1 : b ≤ 1
    · have h2 : b ≤ 2 := by omega
      simp [h1, h2]
    · by_cases h2 : b = 2
      · subst h2; simp
      · have h2' : ¬ b ≤ 2 := by omega
        by_cases h3 : b = 3
        · subst h3; simp
        · simp [h1, h2, h2', h3]
  simpa only [Bounty.Packet617.Forest.Target, Bounty.Packet617.Forest.phi,
    Bounty.Packet617.lengthCost, hval, hu] using res

theorem OMA.solution : OMA.R_Erdos617_erdos_617_R5_H4_R1_H2_R1_H2_R1.H1 := by
  intro r hr ur δ b hb2 pb
  have ld : 0.04347 ≤ δ := by dsimp only [δ]; interval_cases r <;> norm_num
  have ud : δ ≤ 0.05883 := by dsimp only [δ]; interval_cases r <;> norm_num
  have p : Bounty.Packet617.Cutset.Span δ := ⟨ld, ud⟩
  have h1 : Bounty.Packet617.Forest.Holds δ 1 := by
    intro U _ G Y v t h _ gap _ _ _ _
    exact Bounty.Packet617.Forest.first h gap p
  have h2 : Bounty.Packet617.Forest.Holds δ 2 := by
    intro U _ G Y v t h box gap ir pa ge ok
    apply Bounty.Packet617.Forest.reduce h pa p box ir ok ge
    intro v' t' b' iw safe gt up
    exact Bounty.Packet617.Forest.second t' gap p gt up safe
  have hb : Bounty.Packet617.Forest.Holds δ b := by
    by_cases b1 : b = 1
    · subst b1; exact h1
    have b2 : b = 2 := by omega
    subst b2; exact h2
  exact fun {U} instU a instA Y v t => @forest_holds_to_prop _ _ hb pb U instU a instA Y v t
