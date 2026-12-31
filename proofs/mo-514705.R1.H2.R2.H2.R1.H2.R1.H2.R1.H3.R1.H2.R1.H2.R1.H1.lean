import OMAReductions.R_mo_514705_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
import Mathlib

-- Step mo-514705.R1.H2.R2.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H1
-- Credit: @Aranduil

/-!
# A matching of four pairs, one inactive point

Remove the pair consisting of the inactive point and its partner. Index the
remaining eight choices by their active six-point window X. Its partner Y
is obtained by toggling the three remaining pairs. Both contain the same
fixed triple. Deleting the third fixed point from X leaves a five-point
window whose score with the discount from Y accounts for the opposite
half of the original cube.

When the triple contains both pairs through a common point, colour a
variable label according to which of the common points it forms a pair
with, ignoring those that form pairs with neither or both. For either
colour write p and r for the counts on opposite sides. The correction

    (p - r)^2 - min (p + r) (6 - p - r)

has nonpositive sum. An involution toggling one matched pair bounds the
mean square imbalance by the number of labels of that colour, and using
the complementary colour gives the other bound. The retained local
scores plus twice the corrections are nonnegative by the inequalities
below, certified by exhaustive searches on five and six points.

In the other case, only windows with a centre outside the fixed triple
can leave a deficit after transferring four units per negative window.
Replacing that centre by its mate gives a neighbour of score at least 48.
It can pay 16 units to each of its three neighbours. This argument also
covers windows whose inactive point represents its own atom in R.

The original six-point classification and the matching flip lemmas below
are reused from the parent reduction and the solution for two inactive
points. The two-colour argument, its local checks and the proof for one
inactive point are supplied here.
-/

namespace OMA.OneInactive
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/374758 (via LTS Wiki)
-- Credit: @para1lel
-- Source: reductions/mo-514705.R1.H2.R2.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/352637 (via LTS Wiki)
-- Credit: @bigdegenenergy
open Finset

/-- Popcount below 64, by table. -/
def pcT : ℕ := 45832594422234749298105850410103375650784739062395034443511311641156132086032
def pc (t : ℕ) : ℕ := Nat.land (Nat.shiftRight pcT (Nat.mul 4 t)) 15
def bt (M t : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight M t) 1) 1

/-- Adjoin all the sets `a ∩ t`. -/
def ins (vp vn : ℕ → ℕ) (t : ℕ) (k : List ℕ → ℕ → ℕ → ℕ → Bool) :
    List ℕ → List ℕ → ℕ → ℕ → ℕ → Bool
  | [], L, M, p, q => k L M p q
  | a :: as, L, M, p, q =>
    cond (bt M (Nat.land a t)) (ins vp vn t k as L M p q)
      (ins vp vn t k as (Nat.land a t :: L) (Nat.lor M (Nat.shiftLeft 1 (Nat.land a t)))
        (Nat.add p (vp (Nat.land a t))) (Nat.add q (vn (Nat.land a t))))

/-- Branch and bound over the families that are closed under intersection. -/
def srch (vp vn : ℕ → ℕ) (leaf : ℕ → Bool) :
    List ℕ → List ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | [], _, M, p, q, _ => cond (Nat.ble q p) true (leaf M)
  | t :: r, L, M, p, q, rn =>
    cond (Nat.ble (Nat.add q rn) p) true
      (cond (bt M t) (srch vp vn leaf r L M p q (Nat.sub rn (Nat.sub (vn t) (vp t))))
        (cond (srch vp vn leaf r L M p q (Nat.sub rn (Nat.sub (vn t) (vp t))))
          (ins vp vn t (fun L M p q => srch vp vn leaf r L M p q
              (Nat.sub rn (Nat.sub (vn t) (vp t))))
            (t :: L) L M p q) false))

/-- Start with a list of sets. -/
def initL (vp vn : ℕ → ℕ) (ok : ℕ → Bool) (k : List ℕ → ℕ → ℕ → ℕ → Bool) :
    List ℕ → List ℕ → ℕ → ℕ → ℕ → Bool
  | [], L, M, p, q => k L M p q
  | a :: as, L, M, p, q =>
    cond (ok a) (initL vp vn ok k as (a :: L) (Nat.lor M (Nat.shiftLeft 1 a))
      (Nat.add p (vp a)) (Nat.add q (vn a))) (initL vp vn ok k as L M p q)

def restL (vp vn : ℕ → ℕ) (ok : ℕ → Bool) (k : List ℕ → ℕ → Bool) :
    List ℕ → List ℕ → ℕ → Bool
  | [], r, rn => k r rn
  | a :: as, r, rn =>
    cond (ok a) (restL vp vn ok k as (a :: r) (Nat.add rn (Nat.sub (vn a) (vp a))))
      (restL vp vn ok k as r rn)

/-- The sets below 64, small sets first. -/
def ord : List ℕ := [0, 32, 16, 8, 4, 2, 1, 48, 40, 36, 34, 33, 24, 20, 18, 17, 12, 10, 9, 6, 5, 3, 56, 52, 50, 49, 44, 42, 41, 38, 37, 35, 28, 26, 25, 22, 21, 19, 14, 13, 11, 7, 60, 58, 57, 54, 53, 51, 46, 45, 43, 39, 30, 29, 27, 23, 15, 62, 61, 59, 55, 47, 31, 63]

def run (vp vn : ℕ → ℕ) (leaf ok0 ok1 : ℕ → Bool) (p0 q0 : ℕ) : Bool :=
  initL vp vn ok0 (fun L M p q => restL vp vn ok1 (fun r rn => srch vp vn leaf r L M p q rn) ord [] 0)
    ord [] 0 p0 q0

def tab : List ℕ := [
  18446462603027874071, 18446603331926294807, 18446462605175226647, 18374966859431739671,
  18410715272395686167, 18374966861562511127, 17361641481391112471, 17870283317111226647,
  17361641483285950967, 14757395259826700567, 16140901060200956183, 14757395261115190751,
  12297829383904755991, 13835058050987262231, 12297829384620583871, 18446744069414650135,
  18446744069431427351, 18446744069415698711, 18446744069432475927, 18446744069414912279,
  18446744069431689495, 18446744069415960855, 18446744069414781207, 18446744069431558423,
  18446744069415829783, 18446744069415043351, 18446744069414654231, 18446744069431431447,
  18446744069415702807, 18446744069414916375, 18446744069414785303, 18446744069414651159,
  18446744069431428375, 18446744069415699735, 18446744069414913303, 18446744069414782231,
  18446744069414655255, 18446744069414650647, 18446744069431427863, 18446744069415699223,
  18446744069414912791, 18446744069414781719, 18446744069414654743, 18446744069414651671,
  18446744069414650199, 18446744069431427415, 18446744069415698775, 18446744069414912343,
  18446744069414781271, 18446744069414654295, 18446744069414651223, 18446744069414650711,
  18446744069414650167, 18446744069431427383, 18446744069415698743, 18446744069414912311,
  18446744069414781239, 18446744069414654263, 18446744069414651191, 18446744069414650679,
  18446744069414650231, 18446744069414650143, 18446744069431427359, 18446744069415698719,
  18446744069414912287, 18446744069414781215, 18446744069414654239, 18446744069414651167,
  18446744069414650655, 18446744069414650207, 18446744069414650175, 18374686488244846871,
  18410433810303746327, 18374826126221639447, 17361376571850555671, 17870001855019286807,
  17361500747945079287, 14757170086717227287, 16140619598109016343, 14757254525774319071,
  12297641739646861591, 13834776588895322391, 12297688649279712191, 18446462607322710295,
  18446463706834338071, 18446462676042187031, 18446463775553814807, 18446462624502579479,
  18446463724014207255, 18446462693222056215, 18446462615912644887, 18446463715424272663,
  18446462684632121623, 18446462633092514071, 18446462607322714391, 18446463706834342167,
  18446462676042191127, 18446462624502583575, 18446462615912648983, 18446462607322711319,
  18446463706834339095, 18446462676042188055, 18446462624502580503, 18446462615912645911,
  18446462607322715415, 18446462607322710807, 18446463706834338583, 18446462676042187543,
  18446462624502579991, 18446462615912645399, 18446462607322714903, 18446462607322711831,
  18446462607322710359, 18446463706834338135, 18446462676042187095, 18446462624502579543,
  18446462615912644951, 18446462607322714455, 18446462607322711383, 18446462607322710871,
  18446462607322710327, 18446463706834338103, 18446462676042187063, 18446462624502579511,
  18446462615912644919, 18446462607322714423, 18446462607322711351, 18446462607322710839,
  18446462607322710391, 18446462607322710303, 18446463706834338079, 18446462676042187039,
  18446462624502579487, 18446462615912644895, 18446462607322714399, 18446462607322711327,
  18446462607322710815, 18446462607322710367, 18446462607322710335, 17294086460214997271,
  17798506111406571287, 17325612688414470647, 14699973491827002647, 16069123854496300823,
  14721366466243710431, 12249977910571674391, 13763280845282606871, 12261800589749103551,
  18374966863709994775, 18375248338686705431, 18374966932429471511, 18375248407406182167,
  18374966880889863959, 18375248355866574615, 18374966949609340695, 18374966872299929367,
  18375248347276640023, 18374966941019406103, 18374966889479798551, 18374966863711043351,
  18375248338687754007, 18374966932430520087, 18374966880890912535, 18374966872300977943,
  18374966863710256919, 18375248338686967575, 18374966932429733655, 18374966880890126103,
  18374966872300191511, 18374966863711305495, 18374966863710125847, 18375248338686836503,
  18374966932429602583, 18374966880889995031, 18374966872300060439, 18374966863711174423,
  18374966863710387991, 18374966863709994839, 18375248338686705495, 18374966932429471575,
  18374966880889864023, 18374966872299929431, 18374966863711043415, 18374966863710256983,
  18374966863710125911, 18374966863709994807, 18375248338686705463, 18374966932429471543,
  18374966880889863991, 18374966872299929399, 18374966863711043383, 18374966863710256951,
  18374966863710125879, 18374966863709994871, 18374966863709994783, 18375248338686705439,
  18374966932429471519, 18374966880889863967, 18374966872299929375, 18374966863711043359,
  18374966863710256927, 18374966863710125855, 18374966863709994847, 18374966863709994815,
  13889313189205754327, 15055798476219740663, 14180934510959250911, 11574427658387300791,
  12749955467006046711, 11721368634464644031, 17361641485433434615, 17361922960410145271,
  17361642584945062391, 17361924059921773047, 17361641502613303799, 17361922977590014455,
  17361642602124931575, 17361641494023369207, 17361922969000079863, 17361642593534996983,
  17361641511203238391, 17361641485450211831, 17361922960426922487, 17361642584961839607,
  17361641502630081015, 17361641494040146423, 17361641485433696759, 17361922960410407415,
  17361642584945324535, 17361641502613565943, 17361641494023631351, 17361641485450473975,
  17361641485433565687, 17361922960410276343, 17361642584945193463, 17361641502613434871,
  17361641494023500279, 17361641485450342903, 17361641485433827831, 17361641485433435639,
  17361922960410146295, 17361642584945063415, 17361641502613304823, 17361641494023370231,
  17361641485450212855, 17361641485433697783, 17361641485433566711, 17361641485433435127,
  17361922960410145783, 17361642584945062903, 17361641502613304311, 17361641494023369719,
  17361641485450212343, 17361641485433697271, 17361641485433566199, 17361641485433436151,
  17361641485433434623, 17361922960410145279, 17361642584945062399, 17361641502613303807,
  17361641494023369215, 17361641485450211839, 17361641485433696767, 17361641485433565695,
  17361641485433435647, 17361641485433435135, 9838263510273460639, 10145709244835286495,
  9991986377554373567, 14757395263262674399, 14757676738239385055, 14757396362774302175,
  14757677837751012831, 14757395331982151135, 14757676806958861791, 14757396431493778911,
  14757395271852608991, 14757676746829319647, 14757396371364236767, 14757395340572085727,
  14757395263279451615, 14757676738256162271, 14757396362791079391, 14757395331998928351,
  14757395271869386207, 14757395263263722975, 14757676738240433631, 14757396362775350751,
  14757395331983199711, 14757395271853657567, 14757395263280500191, 14757395263262805471,
  14757676738239516127, 14757396362774433247, 14757395331982282207, 14757395271852740063,
  14757395263279582687, 14757395263263854047, 14757395263262678495, 14757676738239389151,
  14757396362774306271, 14757395331982155231, 14757395271852613087, 14757395263279455711,
  14757395263263727071, 14757395263262809567, 14757395263262674911, 14757676738239385567,
  14757396362774302687, 14757395331982151647, 14757395271852609503, 14757395263279452127,
  14757395263263723487, 14757395263262805983, 14757395263262679007, 14757395263262674431,
  14757676738239385087, 14757396362774302207, 14757395331982151167, 14757395271852609023,
  14757395263279451647, 14757395263263723007, 14757395263262805503, 14757395263262678527,
  14757395263262674943, 12297829386768067519, 12298110861744778175, 12297830486279695295,
  12298111961256405951, 12297829455487544255, 12298110930464254911, 12297830554999172031,
  12297829403947936703, 12298110878924647359, 12297830503459564479, 12297829472667413439,
  12297829386784844735, 12298110861761555391, 12297830486296472511, 12297829455504321471,
  12297829403964713919, 12297829386769116095, 12298110861745826751, 12297830486280743871,
  12297829455488592831, 12297829403948985279, 12297829386785893311, 12297829386768329663,
  12298110861745040319, 12297830486279957439, 12297829455487806399, 12297829403948198847,
  12297829386785106879, 12297829386769378239, 12297829386768071615, 12298110861744782271,
  12297830486279699391, 12297829455487548351, 12297829403947940799, 12297829386784848831,
  12297829386769120191, 12297829386768333759, 12297829386768068543, 12298110861744779199,
  12297830486279696319, 12297829455487545279, 12297829403947937727, 12297829386784845759,
  12297829386769117119, 12297829386768330687, 12297829386768072639, 12297829386768067583,
  12298110861744778239, 12297830486279695359, 12297829455487544319, 12297829403947936767,
  12297829386784844799, 12297829386769116159, 12297829386768329727, 12297829386768071679,
  12297829386768068607]
/-- Number of members of `M` that contain `k`, and the size of `M`. -/
def inn (M k : ℕ) : ℕ := ord.foldr (fun s a => cond (bt M s) (Nat.add (Nat.land (Nat.shiftRight s k) 1) a) a) 0
def tot (M : ℕ) : ℕ := ord.foldr (fun s a => cond (bt M s) (Nat.succ a) a) 0
def ng (M k : ℕ) : Bool := Nat.blt (tot M) (Nat.mul 2 (inn M k))
def zm (M i : ℕ) : ℕ := (List.range i).foldr (fun k a => cond (ng M k) (Nat.add (Nat.shiftLeft 1 k) a) a) 0
def sin (M : ℕ) : ℕ := inn M 0 + inn M 1 + inn M 2 + inn M 3 + inn M 4 + inn M 5
def xx (M : ℕ) : ℕ := 6 * tot M + 6 - 2 * sin M
def tri (A : ℕ) (l : List ℕ) : ℕ := l.foldr (fun t a => cond (bt A t) (Nat.land t a) a) 63

open Finset

theorem land_lt {a t N : ℕ} (h : a < N) : Nat.land a t < N :=
  lt_of_le_of_lt (Nat.and_le_left (n := a) (m := t)) h

theorem bt_iff (M t : ℕ) : bt M t = M.testBit t := by
  have h1 : bt M t = Nat.beq ((M >>> t) &&& 1) 1 := rfl
  rw [h1, Nat.testBit, Nat.and_comm 1, Nat.and_one_is_mod]
  rcases Nat.mod_two_eq_zero_or_one (M >>> t) with h | h <;> rw [h] <;> rfl

theorem bt_or (M c s : ℕ) :
    bt (Nat.lor M (Nat.shiftLeft 1 c)) s = true ↔ bt M s = true ∨ s = c := by
  rw [bt_iff, bt_iff]
  change ((M ||| 1 <<< c).testBit s) = true ↔ _
  rw [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]
  rw [Bool.or_eq_true, decide_eq_true_iff, @eq_comm _ c s]

/-- The bookkeeping of the search. -/
structure St (vp vn : ℕ → ℕ) (p0 q0 : ℕ) (b : ℕ → Bool) (L : List ℕ) (M p q : ℕ) : Prop where
  mem : ∀ a ∈ L, a < 64 ∧ b a = true
  bit : ∀ s, bt M s = true ↔ s ∈ L
  nd : L.Nodup
  hp : p = p0 + (L.map vp).sum
  hq : q = q0 + (L.map vn).sum

theorem St.cons {vp vn p0 q0 b L M p q} (h : St vp vn p0 q0 b L M p q) {c : ℕ} (hc : c < 64)
    (hb : b c = true) (hn : ¬ bt M c = true) :
    St vp vn p0 q0 b (c :: L) (Nat.lor M (Nat.shiftLeft 1 c)) (Nat.add p (vp c)) (Nat.add q (vn c)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨hc, hb⟩
    · exact h.mem a ha
  · intro s
    rw [bt_or, h.bit, List.mem_cons, or_comm]
  · exact List.nodup_cons.mpr ⟨fun h' => hn ((h.bit c).mpr h'), h.nd⟩
  · have := h.hp
    simp only [List.map_cons, List.sum_cons, Nat.add_eq]
    omega
  · have := h.hq
    simp only [List.map_cons, List.sum_cons, Nat.add_eq]
    omega

theorem ins_sound {vp vn p0 q0 b} (hcl : ∀ s t, b s = true → b t = true → b (Nat.land s t) = true)
    {t : ℕ} (hbt : b t = true) {k} {C : Prop} {L0 : List ℕ}
    (hk : ∀ L M p q, L0 ⊆ L → k L M p q = true → St vp vn p0 q0 b L M p q → C) :
    ∀ as L M p q, (∀ a ∈ as, a < 64 ∧ b a = true) → L0 ⊆ L → ins vp vn t k as L M p q = true →
      St vp vn p0 q0 b L M p q → C := by
  intro as
  induction as with
  | nil => intro L M p q _ h0 h hS; exact hk L M p q h0 h hS
  | cons a as ih =>
    intro L M p q ha h0 h hS
    obtain ⟨h1, h2⟩ := ha a List.mem_cons_self
    have h3 : ∀ a ∈ as, a < 64 ∧ b a = true := fun x hx => ha x (List.mem_cons_of_mem _ hx)
    rw [ins] at h
    cases hc : bt M (Nat.land a t) with
    | true => rw [hc] at h; exact ih L M p q h3 h0 h hS
    | false =>
      rw [hc] at h
      exact ih _ _ _ _ h3 (fun x hx => List.mem_cons_of_mem _ (h0 hx)) h
        (hS.cons (land_lt h1) (hcl a t h2 hbt) (by rw [hc]; exact Bool.false_ne_true))

/-- The members of `t :: L` contain `t` itself after the insertion. -/
theorem ins_mem {vp vn p0 q0 b} (hcl : ∀ s t, b s = true → b t = true → b (Nat.land s t) = true)
    {t : ℕ} (ht : t < 64) (hbt : b t = true) {k} {C : Prop} {L : List ℕ} {M p q}
    (hS : St vp vn p0 q0 b L M p q) (hn : bt M t = false)
    (h : ins vp vn t k (t :: L) L M p q = true)
    (hk : ∀ L' M p q, L ⊆ L' → t ∈ L' → k L' M p q = true → St vp vn p0 q0 b L' M p q → C) : C := by
  have e : Nat.land t t = t := Nat.and_self t
  rw [ins, e, hn] at h
  refine ins_sound hcl hbt (L0 := t :: L) (fun L' M' p' q' h0 h1 h2 => hk L' M' p' q'
    (fun x hx => h0 (List.mem_cons_of_mem _ hx)) (h0 List.mem_cons_self) h1 h2) L _ _ _ _ hS.mem
    (List.Subset.refl _) h (hS.cons ht hbt (by rw [hn]; exact Bool.false_ne_true))

def valf (vp vn : ℕ → ℕ) (b : ℕ → Bool) : ℤ :=
  ∑ s ∈ range 64, if b s = true then ((vp s : ℤ) - vn s) else 0

theorem prune {vp vn p0 q0 b L M p q} (hS : St vp vn p0 q0 b L M p q) (r : List ℕ) (rn : ℕ)
    (hr : (r.map fun t => vn t - vp t).sum ≤ rn)
    (H : ∀ s < 64, b s = true → s ∈ L ∨ s ∈ r ∨ vn s ≤ vp s) (h : q + rn ≤ p) :
    0 ≤ (p0 : ℤ) - q0 + valf vp vn b := by
  have h1 : (p : ℤ) - q = p0 - q0 + ∑ s ∈ L.toFinset, ((vp s : ℤ) - vn s) := by
    rw [List.sum_toFinset _ hS.nd, hS.hp, hS.hq]
    have : ∀ l : List ℕ, (l.map fun s => ((vp s : ℤ) - vn s)).sum = ((l.map vp).sum : ℕ) - ((l.map vn).sum : ℕ) := by
      intro l
      induction l with
      | nil => simp
      | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; push_cast; ring
    rw [this]; push_cast; ring
  have h2 : ∑ s ∈ r.toFinset, ((vn s - vp s : ℕ) : ℤ) ≤ rn := by
    have h3 : ∀ l : List ℕ, ∑ s ∈ l.toFinset, (vn s - vp s) ≤ (l.map fun t => vn t - vp t).sum := by
      intro l
      induction l with
      | nil => simp
      | cons a l ih =>
        rw [List.toFinset_cons, List.map_cons, List.sum_cons]
        by_cases ha : a ∈ l.toFinset
        · rw [insert_eq_of_mem ha]; omega
        · rw [sum_insert ha]; omega
    have := (h3 r).trans hr
    exact_mod_cast this
  have h3 : ∑ s ∈ L.toFinset, ((vp s : ℤ) - vn s) - ∑ s ∈ r.toFinset, ((vn s - vp s : ℕ) : ℤ)
      ≤ valf vp vn b := by
    have hL : L.toFinset ⊆ range 64 := fun s hs => mem_range.mpr (hS.mem s (List.mem_toFinset.mp hs)).1
    have e1 : ∑ s ∈ L.toFinset, ((vp s : ℤ) - vn s) =
        ∑ s ∈ range 64, if s ∈ L then ((vp s : ℤ) - vn s) else 0 := by
      rw [← sum_filter]
      refine sum_congr ?_ fun _ _ => rfl
      ext s
      simp only [List.mem_toFinset, mem_filter, mem_range]
      exact ⟨fun h => ⟨(hS.mem s h).1, h⟩, fun h => h.2⟩
    have e2 : ∑ s ∈ range 64, (if s ∈ r then ((vn s - vp s : ℕ) : ℤ) else 0) ≤
        ∑ s ∈ r.toFinset, ((vn s - vp s : ℕ) : ℤ) := by
      rw [← sum_filter]
      refine sum_le_sum_of_subset_of_nonneg (fun s hs => List.mem_toFinset.mpr (mem_filter.mp hs).2)
        fun _ _ _ => Int.natCast_nonneg _
    rw [e1]
    refine le_trans (sub_le_sub_left e2 _) ?_
    rw [← sum_sub_distrib, valf]
    refine sum_le_sum fun s hs => ?_
    have hs' := mem_range.mp hs
    by_cases hb : b s = true
    · rw [if_pos hb]
      rcases H s hs' hb with h | h | h
      · rw [if_pos h]; split_ifs <;> omega
      · rw [if_pos h]; split_ifs <;> omega
      · split_ifs <;> omega
    · rw [if_neg hb, if_neg fun h => hb (hS.mem s h).2]
      split_ifs <;> omega
  have h4 : (q : ℤ) + rn ≤ p := by exact_mod_cast h
  linarith

theorem srch_sound {vp vn p0 q0 b} (hcl : ∀ s t, b s = true → b t = true → b (Nat.land s t) = true)
    {leaf : ℕ → Bool} {K : ℕ → Prop} (hK : ∀ s, K s → vn s ≤ vp s) :
    ∀ (r L : List ℕ) (M p q rn : ℕ), (∀ t ∈ r, t < 64) → (r.map fun t => vn t - vp t).sum ≤ rn →
      (∀ s < 64, b s = true → s ∈ L ∨ s ∈ r ∨ K s) →
      srch vp vn leaf r L M p q rn = true → St vp vn p0 q0 b L M p q →
      0 ≤ (p0 : ℤ) - q0 + valf vp vn b ∨
        ∃ (L : List ℕ) (M : ℕ), leaf M = true ∧ (∀ a ∈ L, a < 64 ∧ b a = true) ∧ (∀ s, bt M s = true ↔ s ∈ L) ∧
          ∀ s < 64, b s = true → s ∈ L ∨ K s := by
  intro r
  induction r with
  | nil =>
    intro L M p q rn _ _ H h hS
    rw [srch] at h
    cases hc : Nat.ble q p with
    | true =>
      left
      refine prune hS [] 0 (by simp) (fun s hs hb => ?_) (by simpa using Nat.le_of_ble_eq_true hc)
      rcases H s hs hb with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (hK s h))
    | false =>
      rw [hc] at h
      refine Or.inr ⟨L, M, h, hS.mem, hS.bit, fun s hs hb => ?_⟩
      rcases H s hs hb with h | h | h
      · exact Or.inl h
      · exact absurd h List.not_mem_nil
      · exact Or.inr h
  | cons t r ih =>
    intro L M p q rn hr hrn H h hS
    rw [srch] at h
    have hr' : ∀ t ∈ r, t < 64 := fun x hx => hr x (List.mem_cons_of_mem _ hx)
    have hrn' : (r.map fun t => vn t - vp t).sum ≤ Nat.sub rn (Nat.sub (vn t) (vp t)) := by
      rw [List.map_cons, List.sum_cons] at hrn
      change _ ≤ rn - (vn t - vp t)
      omega
    cases hc : Nat.ble (Nat.add q rn) p with
    | true =>
      left
      refine prune hS (t :: r) rn hrn (fun s hs hb => ?_) (Nat.le_of_ble_eq_true hc)
      rcases H s hs hb with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (hK s h))
    | false =>
      rw [hc] at h
      cases hm : bt M t with
      | true =>
        rw [hm] at h
        refine ih L M p q _ hr' hrn' (fun s hs hb => ?_) h hS
        rcases H s hs hb with h | h | h
        · exact Or.inl h
        · rcases List.mem_cons.mp h with rfl | h
          · exact Or.inl ((hS.bit _).mp hm)
          · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      | false =>
        rw [hm] at h
        change cond (srch vp vn leaf r L M p q (Nat.sub rn (Nat.sub (vn t) (vp t)))) _ false = true at h
        cases h1 : srch vp vn leaf r L M p q (Nat.sub rn (Nat.sub (vn t) (vp t))) with
        | false => rw [h1] at h; exact absurd h Bool.false_ne_true
        | true =>
          rw [h1] at h
          by_cases hb : b t = true
          · refine ins_mem hcl (hr t List.mem_cons_self) hb hS hm h fun L' M' p' q' h2 h3 h4 h5 =>
              ih L' M' p' q' _ hr' hrn' (fun s hs hb => ?_) h4 h5
            rcases H s hs hb with h | h | h
            · exact Or.inl (h2 h)
            · rcases List.mem_cons.mp h with rfl | h
              · exact Or.inl h3
              · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr h)
          · refine ih L M p q _ hr' hrn' (fun s hs hb' => ?_) h1 hS
            rcases H s hs hb' with h | h | h
            · exact Or.inl h
            · rcases List.mem_cons.mp h with rfl | h
              · exact absurd hb' hb
              · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr h)

theorem initL_sound {vp vn p0 q0 b} {ok : ℕ → Bool} {k} {C : Prop} :
    ∀ as L M p q, (∀ a ∈ as, a < 64 ∧ a ∉ L) → as.Nodup → (∀ a ∈ as, ok a = true → b a = true) →
      initL vp vn ok k as L M p q = true → St vp vn p0 q0 b L M p q →
      (∀ L' M p q, L ⊆ L' → (∀ a ∈ as, ok a = true → a ∈ L') → k L' M p q = true →
        St vp vn p0 q0 b L' M p q → C) → C := by
  intro as
  induction as with
  | nil => intro L M p q _ _ _ h hS hk; exact hk L M p q (List.Subset.refl _) (by simp) h hS
  | cons a as ih =>
    intro L M p q ha hnd hok h hS hk
    rw [initL] at h
    obtain ⟨n1, n2⟩ := List.nodup_cons.mp hnd
    have hok' : ∀ a ∈ as, ok a = true → b a = true := fun x hx => hok x (List.mem_cons_of_mem _ hx)
    cases hc : ok a with
    | true =>
      rw [hc] at h
      obtain ⟨h1, h2⟩ := ha a List.mem_cons_self
      refine ih _ _ _ _ (fun x hx => ⟨(ha x (List.mem_cons_of_mem _ hx)).1, fun h' => ?_⟩) n2 hok' h
        (hS.cons h1 (hok a List.mem_cons_self hc) fun h' => h2 ((hS.bit a).mp h')) ?_
      · rcases List.mem_cons.mp h' with rfl | h'
        · exact n1 hx
        · exact (ha x (List.mem_cons_of_mem _ hx)).2 h'
      · intro L' M' p' q' h3 h4 h5 h6
        refine hk L' M' p' q' (fun x hx => h3 (List.mem_cons_of_mem _ hx)) (fun x hx hx' => ?_) h5 h6
        rcases List.mem_cons.mp hx with rfl | hx
        · exact h3 List.mem_cons_self
        · exact h4 x hx hx'
    | false =>
      rw [hc] at h
      refine ih _ _ _ _ (fun x hx => ha x (List.mem_cons_of_mem _ hx)) n2 hok' h hS ?_
      intro L' M' p' q' h3 h4 h5 h6
      refine hk L' M' p' q' h3 (fun x hx hx' => ?_) h5 h6
      rcases List.mem_cons.mp hx with rfl | hx
      · rw [hc] at hx'; exact absurd hx' Bool.false_ne_true
      · exact h4 x hx hx'

theorem restL_sound {vp vn : ℕ → ℕ} {ok : ℕ → Bool} {k} {C : Prop} :
    ∀ as r rn, (∀ a ∈ as, a < 64) → (∀ a ∈ r, a < 64) → (r.map fun t => vn t - vp t).sum ≤ rn →
      restL vp vn ok k as r rn = true →
      (∀ r' rn, r ⊆ r' → (∀ a ∈ as, ok a = true → a ∈ r') → (∀ a ∈ r', a < 64) →
        (r'.map fun t => vn t - vp t).sum ≤ rn → k r' rn = true → C) → C := by
  intro as
  induction as with
  | nil => intro r rn _ h1 h2 h hk; exact hk r rn (List.Subset.refl _) (by simp) h1 h2 h
  | cons a as ih =>
    intro r rn ha h1 h2 h hk
    rw [restL] at h
    have ha' : ∀ a ∈ as, a < 64 := fun x hx => ha x (List.mem_cons_of_mem _ hx)
    cases hc : ok a with
    | true =>
      rw [hc] at h
      refine ih _ _ ha' (fun x hx => ?_) ?_ h ?_
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact ha _ List.mem_cons_self
        · exact h1 x hx
      · rw [List.map_cons, List.sum_cons]
        change _ ≤ rn + (vn a - vp a)
        omega
      · intro r' rn' h3 h4 h5 h6 h7
        refine hk r' rn' (fun x hx => h3 (List.mem_cons_of_mem _ hx)) (fun x hx hx' => ?_) h5 h6 h7
        rcases List.mem_cons.mp hx with rfl | hx
        · exact h3 List.mem_cons_self
        · exact h4 x hx hx'
    | false =>
      rw [hc] at h
      refine ih _ _ ha' h1 h2 h ?_
      intro r' rn' h3 h4 h5 h6 h7
      refine hk r' rn' h3 (fun x hx hx' => ?_) h5 h6 h7
      rcases List.mem_cons.mp hx with rfl | hx
      · rw [hc] at hx'; exact absurd hx' Bool.false_ne_true
      · exact h4 x hx hx'

theorem ord_all : ∀ s < 64, s ∈ ord := by decide +kernel
theorem ord_lt : ∀ s ∈ ord, s < 64 := by decide +kernel
theorem ord_nd : ord.Nodup := by decide +kernel

theorem run_sound {vp vn : ℕ → ℕ} {leaf ok0 ok1 : ℕ → Bool} {p0 q0 : ℕ} {b : ℕ → Bool}
    {K : ℕ → Prop} (h : run vp vn leaf ok0 ok1 p0 q0 = true)
    (hcl : ∀ s t, b s = true → b t = true → b (Nat.land s t) = true)
    (hK : ∀ s, K s → vn s ≤ vp s) (h0 : ∀ s < 64, ok0 s = true → b s = true)
    (h1 : ∀ s < 64, b s = true → ok0 s = true ∨ ok1 s = true ∨ K s) :
    0 ≤ (p0 : ℤ) - q0 + valf vp vn b ∨
      ∃ M, leaf M = true ∧ ∀ s < 64, (bt M s = true → b s = true) ∧ (b s = true → bt M s = true ∨ K s) := by
  rw [run] at h
  refine initL_sound (vp := vp) (vn := vn) (p0 := p0) (q0 := q0) (b := b) ord [] 0 p0 q0
    (fun a ha => ⟨ord_lt a ha, List.not_mem_nil⟩) ord_nd (fun a ha => h0 a (ord_lt a ha)) h
    ⟨by simp, fun s => by simp [bt_iff], List.nodup_nil, by simp, by simp⟩ ?_
  intro L M p q _ h2 h3 h4
  refine restL_sound ord [] 0 ord_lt (by simp) (by simp) h3 ?_
  intro r rn _ h5 h6 h7 h8
  have H : ∀ s < 64, b s = true → s ∈ L ∨ s ∈ r ∨ K s := by
    intro s hs hb
    rcases h1 s hs hb with h | h | h
    · exact Or.inl (h2 s (ord_all s hs) h)
    · exact Or.inr (Or.inl (h5 s (ord_all s hs) h))
    · exact Or.inr (Or.inr h)
  rcases srch_sound hcl hK r L M p q rn h6 h7 H h8 h4 with h | ⟨L', M', a1, a2, a3, a4⟩
  · exact Or.inl h
  · exact Or.inr ⟨M', a1, fun s hs => ⟨fun h => (a2 s ((a3 s).mp h)).2, fun h => (a4 s hs h).imp (a3 s).mpr id⟩⟩

/-- The search for the negative families, with the sets in `I` present and the sets in `O` absent. -/
def runA (I O : ℕ) : Bool :=
  run (fun _ => 6) (fun t => 2 * pc t) (fun M => tab.elem M)
    (fun t => cond (Nat.ble (pc t) 1) true (bt I t))
    (fun t => cond (Nat.ble 2 (pc t)) (cond (bt I t) false (cond (bt O t) false true)) false) 0 0
def ngs (M : ℕ) : ℕ := (List.range 6).foldr (fun k a => cond (ng M k) (tot M + a) a) 0
def ngi (M : ℕ) : ℕ := (List.range 6).foldr (fun k a => cond (ng M k) (2 * inn M k + a) a) 0
def kt2 (M : ℕ) : Bool := bt M 63 && Nat.blt (6 * tot M) (2 * sin M) && Nat.ble (2 * sin M) (6 * tot M + 6) &&
  (List.range 6).all (fun j => bt M (2 ^ j)) && Nat.ble (4 * sin M + ngs M) (12 * tot M + ngi M)

set_option maxHeartbeats 40000000 in
set_option maxHeartbeats 20000000 in
theorem kA1 : runA 0 (2 ^ 61 + 2 ^ 62) = true := by decide +kernel

set_option maxHeartbeats 20000000 in
theorem kA2 : runA (2 ^ 61) (2 ^ 62) = true := by decide +kernel

set_option maxHeartbeats 20000000 in
theorem kA3 : runA (2 ^ 62) (2 ^ 61) = true := by decide +kernel

set_option maxHeartbeats 20000000 in
theorem kA4 : runA (2 ^ 60 + 2 ^ 61 + 2 ^ 62) 0 = true := by decide +kernel

set_option maxHeartbeats 20000000 in
theorem kLow : (List.range 63).all (fun l => run (fun _ => pc l) (fun t => 2 * pc t) (fun _ => false)
    (fun t => cond (Nat.ble (pc t) 1) (Nat.beq (Nat.land t l) t) false)
    (fun t => cond (Nat.ble 2 (pc t)) (Nat.beq (Nat.land t l) t) false) 0 0) = true := by decide +kernel

theorem k2 : tab.all kt2 = true := by decide +kernel

theorem kc : ∀ M ∈ tab, ∃ j < 6, ∀ s < 64, bt M s = true → bt s j = false → pc s ≤ 2 := by decide +kernel

/-- Signed count of `j`. -/
def EE (b : ℕ → Bool) (j : ℕ) : ℤ :=
  ∑ s ∈ range 64, if b s = true then (if bt s j = true then -1 else 1) else 0

theorem pc_card : ∀ s < 64, pc s = ((range 6).filter fun j => bt s j = true).card := by decide +kernel
theorem pc_and : ∀ z < 64, ∀ s < 64, (∑ j ∈ range 6, if bt z j = true then (if bt s j = true then (-1 : ℤ) else 1) else 0)
    = (pc z : ℤ) - 2 * (pc (Nat.land s z) : ℤ) := by decide +kernel
theorem land_eq : ∀ s < 64, ∀ l < 64, (∀ j < 6, bt s j = true → bt l j = true) → Nat.land s l = s := by
  decide +kernel
theorem pc_mono : ∀ s < 64, pc s ≤ 6 := by decide +kernel
theorem pc_one : ∀ t < 64, pc t = 1 → ∃ j < 6, t = 2 ^ j := by decide +kernel
theorem pc_zero : ∀ t < 64, pc t = 0 → t = 0 := by decide +kernel
theorem bt_pow : ∀ j < 6, ∀ i < 6, bt (2 ^ j) i = true → i = j := by decide +kernel
theorem bt_pow' : ∀ j < 6, bt (2 ^ j) j = true := by decide +kernel
theorem all6 {p : ℕ → Prop} (h0 : p 0) (h1 : p 1) (h2 : p 2) (h3 : p 3) (h4 : p 4) (h5 : p 5) :
    ∀ j < 6, p j := by
  intro j hj
  interval_cases j <;> assumption

def zz (g : ℕ → Bool) (i : ℕ) : ℕ :=
  (List.range i).foldr (fun k a => cond (g k) (Nat.add (Nat.shiftLeft 1 k) a) a) 0

theorem zz_spec (g : ℕ → Bool) : ∀ i ≤ 6, zz g i < 2 ^ i ∧ ∀ j, bt (zz g i) j = true ↔ j < i ∧ g j = true := by
  have key : ∀ i, zz g i < 2 ^ i ∧ ∀ j, bt (zz g i) j = true ↔ j < i ∧ g j = true := by
    intro i
    induction i with
    | zero => exact ⟨by simp [zz], fun j => by simp [zz, bt_iff]⟩
    | succ i ih =>
      have aux : ∀ (l : List ℕ) (c : ℕ), l.foldr (fun k a => cond (g k) (Nat.add (Nat.shiftLeft 1 k) a) a) c =
          l.foldr (fun k a => cond (g k) (Nat.add (Nat.shiftLeft 1 k) a) a) 0 + c := by
        intro l c
        induction l with
        | nil => simp
        | cons x l ih =>
          rw [List.foldr_cons, List.foldr_cons, ih]
          cases g x
          · rfl
          · exact (Nat.add_assoc _ _ _).symm
      have e : zz g (i + 1) = zz g i + cond (g i) (2 ^ i) 0 := by
        rw [zz, List.range_succ, List.foldr_append, aux, List.foldr_cons, List.foldr_nil]
        have h : cond (g i) (Nat.add (Nat.shiftLeft 1 i) 0) 0 = cond (g i) (2 ^ i) 0 := by
          have h' : Nat.add (Nat.shiftLeft 1 i) 0 = 2 ^ i := Nat.one_shiftLeft i
          rw [h']
        rw [h, zz]
      obtain ⟨h1, h2⟩ := ih
      rw [e]
      cases hg : g i with
      | false =>
        refine ⟨by rw [pow_succ]; simp only [cond_false]; omega, fun j => ?_⟩
        rw [cond_false, Nat.add_zero, h2]
        constructor
        · rintro ⟨a, b⟩; exact ⟨by omega, b⟩
        · rintro ⟨a, b⟩
          refine ⟨?_, b⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp a with h | rfl
          · exact h
          · rw [hg] at b; exact absurd b Bool.false_ne_true
      | true =>
        refine ⟨by rw [pow_succ]; simp only [cond_true]; omega, fun j => ?_⟩
        rw [cond_true, bt_iff, Nat.add_comm]
        rcases lt_trichotomy j i with h | rfl | h
        · rw [Nat.testBit_two_pow_add_gt h, ← bt_iff, h2]
          exact ⟨fun h' => ⟨by omega, h'.2⟩, fun h' => ⟨h, h'.2⟩⟩
        · rw [Nat.testBit_two_pow_add_eq, ← bt_iff]
          refine ⟨fun _ => ⟨by omega, hg⟩, fun _ => ?_⟩
          cases hb : bt (zz g j) j with
          | false => rfl
          | true => exact absurd ((h2 j).mp hb).1 (lt_irrefl _)
        · rw [Nat.testBit_lt_two_pow]
          · exact ⟨fun h' => absurd h' Bool.false_ne_true, fun h' => absurd h'.1 (by omega)⟩
          · calc 2 ^ i + zz g i < 2 ^ i + 2 ^ i := by omega
              _ = 2 ^ (i + 1) := by rw [pow_succ]; ring
              _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) h
  exact fun i _ => key i

/-- A family of subsets of six labelled points, closed under intersection; `rho` are the points which
represent an atom. -/
structure Cod (b : ℕ → Bool) (rho : Finset ℕ) : Prop where
  cl : ∀ s t, b s = true → b t = true → b (Nat.land s t) = true
  zero : b 0 = true
  sub : rho ⊆ range 6
  live : ∀ j ∈ rho, b (2 ^ j) = true ∨ ∀ s < 64, b s = true → ¬ bt s j = true
  dead : ∀ j < 6, j ∉ rho → ∀ s < 64, b s = true → ¬ bt s j = true

theorem Cod.mask {b rho} (h : Cod b rho) : ∃ l < 64, (∀ j < 6, bt l j = true ↔ b (2 ^ j) = true) ∧
    (∀ s < 64, b s = true → Nat.land s l = s) ∧ pc l ≤ rho.card := by
  obtain ⟨hl, hz⟩ := zz_spec (fun j => b (2 ^ j)) 6 le_rfl
  generalize zz (fun j => b (2 ^ j)) 6 = l at hl hz
  have hb : ∀ j < 6, bt l j = b (2 ^ j) := fun j hj => by
    rw [Bool.eq_iff_iff, hz]
    exact ⟨fun h => h.2, fun h => ⟨hj, h⟩⟩
  norm_num at hl
  have hr : ∀ j < 6, ∀ s < 64, b s = true → bt s j = true → j ∈ rho ∧ b (2 ^ j) = true := by
    intro j hj s hs hbs hsj
    by_cases hjr : j ∈ rho
    · refine ⟨hjr, ?_⟩
      rcases h.live j hjr with h' | h'
      · exact h'
      · exact absurd hsj (h' s hs hbs)
    · exact absurd hsj (h.dead j hj hjr s hs hbs)
  refine ⟨l, hl, fun j hj => by rw [hb j hj], fun s hs hbs => ?_, ?_⟩
  · exact land_eq s hs l hl fun j hj hsj => by rw [hb j hj]; exact (hr j hj s hs hbs hsj).2
  · rw [pc_card l hl]
    refine card_le_card fun j hj => ?_
    obtain ⟨h1, h2⟩ := mem_filter.mp hj
    have h1' := mem_range.mp h1
    rw [hb j h1'] at h2
    exact (hr j h1' (2 ^ j) (by interval_cases j <;> norm_num) h2 (bt_pow' j h1')).1

/-- Sum of the signed counts over the representatives. -/
theorem Cod.sum {b rho} (h : Cod b rho) :
    ∑ j ∈ rho, EE b j = ∑ s ∈ range 64, if b s = true then ((rho.card : ℤ) - 2 * pc s) else 0 := by
  simp only [EE]
  rw [sum_comm]
  refine sum_congr rfl fun s hs => ?_
  have hs' := mem_range.mp hs
  split_ifs with hb
  · have h1 : ∑ j ∈ rho, (if bt s j = true then (-1 : ℤ) else 1) =
        ∑ j ∈ rho, (1 - 2 * (if bt s j = true then (1 : ℤ) else 0)) :=
      sum_congr rfl fun j _ => by split_ifs <;> norm_num
    rw [h1, sum_sub_distrib, ← mul_sum, ← sum_filter, sum_const, sum_const, pc_card s hs']
    have h2 : rho.filter (fun j => bt s j = true) = (range 6).filter fun j => bt s j = true := by
      ext j
      simp only [mem_filter]
      refine ⟨fun h' => ⟨h.sub h'.1, h'.2⟩, fun h' => ⟨?_, h'.2⟩⟩
      by_contra hj
      exact h.dead j (mem_range.mp h'.1) hj s hs' hb h'.2
    rw [h2]
    simp
  · simp

theorem ble_iff {a b : ℕ} : Nat.ble a b = true ↔ a ≤ b := Iff.of_eq Nat.ble_eq
theorem beq_iff' {a b : ℕ} : Nat.beq a b = true ↔ a = b := Iff.of_eq Nat.beq_eq

theorem sing_of {b : ℕ → Bool} {l : ℕ} (h0 : b 0 = true) (hl : ∀ j < 6, bt l j = true ↔ b (2 ^ j) = true)
    (t : ℕ) (ht : t < 64) (h1 : pc t ≤ 1) (h2 : Nat.land t l = t) : b t = true := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with h | h
  · rw [pc_zero t ht h]; exact h0
  · obtain ⟨j, hj, rfl⟩ := pc_one t ht h
    refine (hl j hj).mp ?_
    have h3 := bt_pow' j hj
    rw [← h2, bt_iff] at h3
    change ((2 ^ j &&& l).testBit j) = true at h3
    rw [Nat.testBit_and, Bool.and_eq_true] at h3
    rw [bt_iff]
    exact h3.2

theorem nope : ∀ s < 64, ¬ bt 0 s = true := by decide +kernel
theorem mem61 : ∀ s < 64, bt (2 ^ 61) s = true → s = 61 := by decide +kernel
theorem mem62 : ∀ s < 64, bt (2 ^ 62) s = true → s = 62 := by decide +kernel
theorem mem2 : ∀ s < 64, bt (2 ^ 61 + 2 ^ 62) s = true → s = 61 ∨ s = 62 := by decide +kernel
theorem mem3 : ∀ s < 64, bt (2 ^ 60 + 2 ^ 61 + 2 ^ 62) s = true → s = 60 ∨ s = 61 ∨ s = 62 := by decide +kernel

theorem runA_sound {b : ℕ → Bool} (hcl : ∀ s t, b s = true → b t = true → b (Nat.land s t) = true)
    (h1 : ∀ s < 64, pc s ≤ 1 → b s = true) (I O : ℕ) (hr : runA I O = true)
    (hI : ∀ s < 64, bt I s = true → b s = true) (hO : ∀ s < 64, bt O s = true → b s = false) :
    0 ≤ valf (fun _ => 6) (fun t => 2 * pc t) b ∨ ∃ M ∈ tab, ∀ s < 64, b s = bt M s := by
  rcases run_sound (b := b) (K := fun _ => False) hr hcl (fun _ h => h.elim)
    (fun s hs hs' => by
      cases hc : Nat.ble (pc s) 1 with
      | false => rw [hc] at hs'; exact hI s hs hs'
      | true => exact h1 s hs (ble_iff.mp hc))
    (fun s hs hb => by
      rcases Nat.lt_or_ge (pc s) 2 with h' | h'
      · left; rw [ble_iff.mpr (show pc s ≤ 1 by omega)]; rfl
      · cases ci : bt I s with
        | true => left; cases Nat.ble (pc s) 1 <;> rfl
        | false =>
          right; left
          have co : bt O s = false := by
            rw [← Bool.not_eq_true]; intro h; rw [hO s hs h] at hb; exact Bool.false_ne_true hb
          rw [ble_iff.mpr h', co]; rfl) with h5 | ⟨M, h5, h6⟩
  · left; simpa using h5
  · refine Or.inr ⟨M, List.elem_iff.mp h5, fun s hs => ?_⟩
    have := h6 s hs
    rw [Bool.eq_iff_iff]
    exact ⟨fun h' => (this.2 h').resolve_right id, this.1⟩

/-- The classification of the families with negative total. -/
theorem classify {b rho} (h : Cod b rho) (hneg : ∑ j ∈ rho, EE b j < 0) :
    ∃ M ∈ tab, ∀ s < 64, b s = bt M s := by
  obtain ⟨l, hl, h1, h2, h3⟩ := h.mask
  rw [h.sum] at hneg
  have h4 : ∑ s ∈ range 64, (if b s = true then ((pc l : ℤ) - 2 * pc s) else 0) < 0 := by
    refine lt_of_le_of_lt (sum_le_sum fun s _ => ?_) hneg
    have : (pc l : ℤ) ≤ rho.card := by exact_mod_cast h3
    split_ifs <;> linarith
  by_cases h63 : l = 63
  · subst h63
    have hl' : ∀ s < 64, Nat.land s 63 = s := by decide +kernel
    have R := runA_sound h.cl (fun s hs hs' => sing_of h.zero h1 s hs hs' (hl' s hs))
    have R' : 0 ≤ valf (fun _ => 6) (fun t => 2 * pc t) b ∨ ∃ M ∈ tab, ∀ s < 64, b s = bt M s := by
      cases c2 : b 62 with
      | false =>
        cases c1 : b 61 with
        | false =>
          refine R _ _ kA1 (fun s hs hm => absurd hm (nope s hs)) fun s hs hm => ?_
          rcases mem2 s hs hm with rfl | rfl
          · exact c1
          · exact c2
        | true =>
          exact R _ _ kA2 (fun s hs hm => (mem61 s hs hm).symm ▸ c1) fun s hs hm => (mem62 s hs hm).symm ▸ c2
      | true =>
        cases c1 : b 61 with
        | false =>
          exact R _ _ kA3 (fun s hs hm => (mem62 s hs hm).symm ▸ c2) fun s hs hm => (mem61 s hs hm).symm ▸ c1
        | true =>
          refine R _ _ kA4 (fun s hs hm => ?_) fun s hs hm => absurd hm (nope s hs)
          rcases mem3 s hs hm with rfl | rfl | rfl
          · exact h.cl 61 62 c1 c2
          · exact c1
          · exact c2
    rcases R' with h5 | h5
    · exfalso
      rw [valf] at h5
      have e : pc 63 = 6 := by decide +kernel
      rw [e] at h4
      push_cast at h5 h4
      linarith
    · exact h5
  · exfalso
    have hk := List.all_eq_true.mp kLow l (List.mem_range.mpr (by omega))
    rcases run_sound (b := b) (K := fun _ => False) hk h.cl (fun _ h => h.elim)
      (fun s hs hs' => by
        cases hc : Nat.ble (pc s) 1 with
        | false => rw [hc] at hs'; exact absurd hs' Bool.false_ne_true
        | true => rw [hc] at hs'; exact sing_of h.zero h1 s hs (ble_iff.mp hc) (beq_iff'.mp hs'))
      (fun s hs hb => by
        have h7 := beq_iff'.mpr (h2 s hs hb)
        rcases Nat.lt_or_ge (pc s) 2 with h' | h'
        · left
          rw [ble_iff.mpr (show pc s ≤ 1 by omega)]
          exact h7
        · right; left
          rw [ble_iff.mpr h']
          exact h7) with h5 | ⟨M, h5, _⟩
    · rw [valf] at h5
      push_cast at h5 h4
      linarith
    · exact absurd h5 Bool.false_ne_true

theorem fold_sum (c : ℕ → Bool) (F : ℕ → ℕ) (l : List ℕ) (hl : l.Nodup) :
    l.foldr (fun s a => cond (c s) (F s + a) a) 0 = ∑ s ∈ l.toFinset, if c s = true then F s else 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨h1, h2⟩ := List.nodup_cons.mp hl
    rw [List.foldr_cons, ih h2, List.toFinset_cons, sum_insert (by simpa using h1)]
    cases c a <;> simp

theorem ord_fin : ord.toFinset = range 64 := by decide +kernel

theorem tot_eq (M : ℕ) : tot M = ∑ s ∈ range 64, if bt M s = true then 1 else 0 := by
  rw [← ord_fin, ← fold_sum (bt M) (fun _ => 1) ord ord_nd, tot]
  congr 1
  funext s a
  cases bt M s
  · rfl
  · change a + 1 = 1 + a
    omega

theorem inn_eq (M j : ℕ) :
    inn M j = ∑ s ∈ range 64, if bt M s = true then (if bt s j = true then 1 else 0) else 0 := by
  rw [← ord_fin, ← fold_sum (bt M) (fun s => if bt s j = true then 1 else 0) ord ord_nd, inn]
  congr 1
  funext s a
  cases bt M s
  · rfl
  · change ((s >>> j) &&& 1) + a = _ + a
    congr 1
    have h : bt s j = Nat.beq ((s >>> j) &&& 1) 1 := rfl
    rw [h, Nat.and_one_is_mod]
    rcases Nat.mod_two_eq_zero_or_one (s >>> j) with h | h <;> rw [h] <;> rfl

theorem EE_eq {b : ℕ → Bool} {M : ℕ} (h : ∀ s < 64, b s = bt M s) (j : ℕ) :
    EE b j = (tot M : ℤ) - 2 * inn M j := by
  rw [tot_eq, inn_eq, EE]
  push_cast
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun s hs => ?_
  rw [h s (mem_range.mp hs)]
  split_ifs <;> norm_num

theorem ng_iff {b : ℕ → Bool} {M : ℕ} (h : ∀ s < 64, b s = bt M s) (j : ℕ) :
    ng M j = true ↔ EE b j < 0 := by
  rw [EE_eq h, ng, Nat.blt, Nat.ble_eq]
  change tot M + 1 ≤ 2 * inn M j ↔ _
  omega

theorem six_sum (F : ℕ → ℤ) : ∑ j ∈ range 6, F j = F 0 + F 1 + F 2 + F 3 + F 4 + F 5 := by
  simp [sum_range_succ]

theorem EE_sum {b : ℕ → Bool} {M : ℕ} (h : ∀ s < 64, b s = bt M s) :
    ∑ j ∈ range 6, EE b j = 6 * (tot M : ℤ) - 2 * sin M := by
  rw [six_sum, EE_eq h, EE_eq h, EE_eq h, EE_eq h, EE_eq h, EE_eq h, sin]
  push_cast
  ring


theorem range_nd (n : ℕ) : (List.range n).Nodup := List.nodup_range
theorem range_fin (n : ℕ) : (List.range n).toFinset = range n := by
  ext; simp

/-- Facts of the table in terms of the signed counts. -/
theorem facts {b : ℕ → Bool} {M : ℕ} (hM : M ∈ tab) (h : ∀ s < 64, b s = bt M s) :
    b 63 = true ∧ (∀ j < 6, b (2 ^ j) = true) ∧ 2 * ((xx M : ℕ) : ℤ) - 12 = 2 * ∑ j ∈ range 6, EE b j ∧
    0 ≤ ∑ j ∈ range 6, (if EE b j < 0 then (1 : ℤ) else 2) * EE b j := by
  have h2 := List.all_eq_true.mp k2 M hM
  simp only [kt2, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h2
  obtain ⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩ := h2
  have a3' := ble_iff.mp a3
  have a5' := ble_iff.mp a5
  refine ⟨by rw [h 63 (by norm_num)]; exact a1, fun j hj => ?_, ?_, ?_⟩
  · rw [h _ (by interval_cases j <;> norm_num)]; exact a4 j hj
  · rw [EE_sum h, xx]
    push_cast [Nat.cast_sub a3']
    ring
  · have e1 : ngs M = ∑ j ∈ range 6, if ng M j = true then tot M else 0 := by
      rw [← range_fin, ← fold_sum (ng M) (fun _ => tot M) _ (range_nd 6), ngs]
    have e2 : ngi M = ∑ j ∈ range 6, if ng M j = true then 2 * inn M j else 0 := by
      rw [← range_fin, ← fold_sum (ng M) (fun k => 2 * inn M k) _ (range_nd 6), ngi]
    have e3 : ∑ j ∈ range 6, (if EE b j < 0 then (1 : ℤ) else 2) * EE b j =
        2 * ∑ j ∈ range 6, EE b j - ((ngs M : ℕ) : ℤ) + ((ngi M : ℕ) : ℤ) := by
      rw [e1, e2]
      push_cast
      rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      have h5 := ng_iff h j
      by_cases h6 : EE b j < 0
      · rw [if_pos h6, if_pos (h5.mpr h6), if_pos (h5.mpr h6), EE_eq h]; ring
      · rw [if_neg h6, if_neg fun h' => h6 (h5.mp h'), if_neg fun h' => h6 (h5.mp h')]; ring
    rw [e3, EE_sum h]
    have : (4 * (sin M : ℤ) + ngs M) ≤ 12 * tot M + ngi M := by exact_mod_cast a5'
    linarith


section Points


variable {α : Type*} [DecidableEq α]

/-- The hypotheses on the family and on the representatives of the atoms. -/
structure Fam (D : Finset (Finset α)) (R : Finset α) : Prop where
  zero : ∅ ∈ D
  cl : ∀ S ∈ D, ∀ T ∈ D, S ∩ T ∈ D
  atom : ∀ k, ∃ V ∈ D, k ∈ V ∧ ∀ T ∈ D, T ⊆ V → T.Nonempty → T = V
  rep : ∀ k, ∃ r ∈ R, ∀ T ∈ D, k ∈ T ↔ r ∈ T
  uni : ∀ r ∈ R, ∀ s ∈ R, (∀ T ∈ D, r ∈ T ↔ s ∈ T) → r = s

def ee (D : Finset (Finset α)) (Q : Finset α) (k : α) : ℤ :=
  ((D.filter fun T => T ⊆ Q ∧ k ∉ T).card : ℤ) - ((D.filter fun T => T ⊆ Q ∧ k ∈ T).card : ℤ)

def xs (D : Finset (Finset α)) (R Q : Finset α) : ℤ := ∑ k ∈ Q.filter (· ∈ R), ee D Q k

def emb (f : ℕ → α) (s : ℕ) : Finset α := ((range 6).filter fun j => bt s j = true).image f

def code (D : Finset (Finset α)) (R Q : Finset α) (f : ℕ → α) (s : ℕ) : Bool :=
  decide (∃ T ∈ D, T ⊆ Q ∧ T ∩ R = emb f s)

/-- `f` lists the six points of `Q`. -/
structure En (Q : Finset α) (f : ℕ → α) : Prop where
  inj : ∀ i < 6, ∀ j < 6, f i = f j → i = j
  img : (range 6).image f = Q

theorem En.mem {Q : Finset α} {f} (h : En Q f) {j : ℕ} (hj : j < 6) : f j ∈ Q := by
  rw [← h.img]; exact mem_image_of_mem f (mem_range.mpr hj)

theorem En.ex {Q : Finset α} {f} (h : En Q f) {k} (hk : k ∈ Q) : ∃ j < 6, f j = k := by
  rw [← h.img] at hk
  obtain ⟨j, hj, e⟩ := mem_image.mp hk
  exact ⟨j, mem_range.mp hj, e⟩

theorem En.mem_emb {Q : Finset α} {f} (h : En Q f) {j : ℕ} (hj : j < 6) (s : ℕ) :
    f j ∈ emb f s ↔ bt s j = true := by
  constructor
  · intro h'
    obtain ⟨i, hi, e⟩ := mem_image.mp h'
    obtain ⟨h1, h2⟩ := mem_filter.mp hi
    rwa [← h.inj i (mem_range.mp h1) j hj e]
  · exact fun h' => mem_image_of_mem f (mem_filter.mpr ⟨mem_range.mpr hj, h'⟩)

theorem En.emb_sub {Q : Finset α} {f} (h : En Q f) (s : ℕ) : emb f s ⊆ Q := by
  rw [← h.img]; exact image_subset_image (filter_subset _ _)

theorem bt_land (s t j : ℕ) : bt (Nat.land s t) j = true ↔ bt s j = true ∧ bt t j = true := by
  rw [bt_iff, bt_iff, bt_iff]
  change ((s &&& t).testBit j) = true ↔ _
  rw [Nat.testBit_and, Bool.and_eq_true]

theorem En.ext {Q : Finset α} {f} (h : En Q f) {A B : Finset α} (hA : A ⊆ Q) (hB : B ⊆ Q)
    (H : ∀ j < 6, f j ∈ A ↔ f j ∈ B) : A = B := by
  ext k
  constructor
  · intro hk
    obtain ⟨j, hj, rfl⟩ := h.ex (hA hk)
    exact (H j hj).mp hk
  · intro hk
    obtain ⟨j, hj, rfl⟩ := h.ex (hB hk)
    exact (H j hj).mpr hk

theorem En.emb_land {Q : Finset α} {f} (h : En Q f) (s t : ℕ) :
    emb f (Nat.land s t) = emb f s ∩ emb f t := by
  refine h.ext (h.emb_sub _) (inter_subset_left.trans (h.emb_sub _)) fun j hj => ?_
  rw [mem_inter, h.mem_emb hj, h.mem_emb hj, h.mem_emb hj, bt_land]

theorem En.emb_surj {Q : Finset α} {f} (h : En Q f) {S : Finset α} (hS : S ⊆ Q) :
    ∃ s < 64, emb f s = S := by
  obtain ⟨h1, h2⟩ := zz_spec (fun j => decide (f j ∈ S)) 6 le_rfl
  refine ⟨_, by simpa using h1, h.ext (h.emb_sub _) hS fun j hj => ?_⟩
  rw [h.mem_emb hj, h2]
  simp [hj]

theorem En.emb_inj {Q : Finset α} {f} (h : En Q f) {s t : ℕ} (hs : s < 64) (ht : t < 64)
    (e : emb f s = emb f t) : s = t := by
  refine Nat.eq_of_testBit_eq fun j => ?_
  by_cases hj : j < 6
  · rw [Bool.eq_iff_iff, ← bt_iff, ← bt_iff, ← h.mem_emb hj, ← h.mem_emb hj, e]
  · have h64 : 64 ≤ 2 ^ j := (show 64 = 2 ^ 6 by norm_num) ▸ Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]

theorem code_iff {D : Finset (Finset α)} {R Q : Finset α} {f} {s : ℕ} :
    code D R Q f s = true ↔ ∃ T ∈ D, T ⊆ Q ∧ T ∩ R = emb f s := decide_eq_true_iff

theorem Fam.trace {D : Finset (Finset α)} {R} (F : Fam D R) {S T} (hS : S ∈ D) (hT : T ∈ D)
    (e : S ∩ R = T ∩ R) : S = T := by
  ext k
  obtain ⟨r, hr, h⟩ := F.rep k
  rw [h S hS, h T hT]
  have : r ∈ S ∩ R ↔ r ∈ T ∩ R := by rw [e]
  simpa [hr] using this

theorem Fam.sing {D : Finset (Finset α)} {R} (F : Fam D R) {k} (hk : {k} ∈ D) : k ∈ R := by
  obtain ⟨r, hr, h⟩ := F.rep k
  have := (h _ hk).mp (mem_singleton_self k)
  rwa [mem_singleton.mp this] at hr

theorem code_cod {D : Finset (Finset α)} {R Q : Finset α} {f} (F : Fam D R) (h : En Q f) :
    Cod (code D R Q f) ((range 6).filter fun j => f j ∈ R) := by
  refine ⟨?_, ?_, filter_subset _ _, ?_, ?_⟩
  · intro s t hs ht
    obtain ⟨S, h1, h2, h3⟩ := code_iff.mp hs
    obtain ⟨T, k1, k2, k3⟩ := code_iff.mp ht
    refine code_iff.mpr ⟨S ∩ T, F.cl S h1 T k1, inter_subset_left.trans h2, ?_⟩
    rw [h.emb_land, ← h3, ← k3]
    ext k; simp only [mem_inter]; tauto
  · refine code_iff.mpr ⟨∅, F.zero, empty_subset _, ?_⟩
    rw [empty_inter]
    refine h.ext (empty_subset _) (h.emb_sub _) fun j hj => ?_
    rw [h.mem_emb hj, bt_iff]; simp
  · intro j hj
    obtain ⟨h1, h2⟩ := mem_filter.mp hj
    have hj' := mem_range.mp h1
    obtain ⟨V, hV, hk, hVm⟩ := F.atom (f j)
    have hsub : ∀ T ∈ D, f j ∈ T → V ⊆ T := fun T hT hjT => by
      have := hVm (V ∩ T) (F.cl V hV T hT) inter_subset_left ⟨f j, mem_inter.mpr ⟨hk, hjT⟩⟩
      exact this ▸ inter_subset_right
    by_cases hVQ : V ⊆ Q
    · left
      refine code_iff.mpr ⟨V, hV, hVQ, h.ext (inter_subset_left.trans hVQ) (h.emb_sub _) fun i hi => ?_⟩
      rw [h.mem_emb hi]
      constructor
      · intro hiV
        obtain ⟨a, b⟩ := mem_inter.mp hiV
        have : f i = f j := F.uni _ b _ h2 fun T hT => by
          constructor
          · intro hiT
            have := hVm (V ∩ T) (F.cl V hV T hT) inter_subset_left ⟨f i, mem_inter.mpr ⟨a, hiT⟩⟩
            exact (mem_inter.mp (this.symm ▸ hk)).2
          · exact fun hjT => hsub T hT hjT a
        rw [h.inj i hi j hj' this]
        exact bt_pow' j hj'
      · intro hb
        rw [bt_pow j hj' i hi hb]
        exact mem_inter.mpr ⟨hk, h2⟩
    · right
      intro s _ hs hbs
      obtain ⟨T, k1, k2, k3⟩ := code_iff.mp hs
      have := (h.mem_emb hj' s).mpr hbs
      rw [← k3] at this
      exact hVQ ((hsub T k1 (mem_inter.mp this).1).trans k2)
  · intro j hj hjr s _ hs hbs
    obtain ⟨T, k1, k2, k3⟩ := code_iff.mp hs
    have := (h.mem_emb hj s).mpr hbs
    rw [← k3] at this
    exact hjr (mem_filter.mpr ⟨mem_range.mpr hj, (mem_inter.mp this).2⟩)

theorem ee_code {D : Finset (Finset α)} {R Q : Finset α} {f} (F : Fam D R) (h : En Q f) {j : ℕ}
    (hj : j < 6) (hjR : f j ∈ R) : ee D Q (f j) = EE (code D R Q f) j := by
  have h1 : ee D Q (f j) = ∑ T ∈ D.filter (· ⊆ Q), if f j ∈ T then (-1 : ℤ) else 1 := by
    rw [ee, ← filter_filter, ← filter_filter, sum_ite, sum_const, sum_const]
    simp only [nsmul_eq_mul]
    ring
  rw [h1, EE, ← sum_filter]
  symm
  have ex : ∀ s ∈ (range 64).filter (fun s => code D R Q f s = true), ∃ T ∈ D, T ⊆ Q ∧ T ∩ R = emb f s :=
    fun s hs => code_iff.mp (mem_filter.mp hs).2
  choose! t ht using ex
  refine sum_bij (fun s _ => t s) (fun s hs => ?_) (fun s hs s' hs' e => ?_) (fun T hT => ?_) (fun s hs => ?_)
  · exact mem_filter.mpr ⟨(ht s hs).1, (ht s hs).2.1⟩
  · refine h.emb_inj (mem_range.mp (mem_filter.mp hs).1) (mem_range.mp (mem_filter.mp hs').1) ?_
    rw [← (ht s hs).2.2, ← (ht s' hs').2.2]
    exact congrArg (· ∩ R) e
  · obtain ⟨h2, h3⟩ := mem_filter.mp hT
    obtain ⟨s, hs, e⟩ := h.emb_surj (inter_subset_left.trans h3 : T ∩ R ⊆ Q)
    have hm : s ∈ (range 64).filter (fun s => code D R Q f s = true) :=
      mem_filter.mpr ⟨mem_range.mpr hs, code_iff.mpr ⟨T, h2, h3, e.symm⟩⟩
    exact ⟨s, hm, F.trace (ht s hm).1 h2 ((ht s hm).2.2.trans e)⟩
  · refine if_congr ?_ rfl rfl
    rw [← h.mem_emb hj, ← (ht s hs).2.2, mem_inter]
    simp [hjR]

theorem En.sum {R Q : Finset α} {f} (h : En Q f) (G : α → ℤ) :
    ∑ k ∈ Q.filter (· ∈ R), G k = ∑ j ∈ (range 6).filter (fun j => f j ∈ R), G (f j) := by
  have e : Q.filter (· ∈ R) = ((range 6).filter (fun j => f j ∈ R)).image f := by
    rw [← h.img, filter_image]
  rw [e, sum_image]
  intro i hi j hj e
  exact h.inj i (mem_range.mp (mem_filter.mp hi).1) j (mem_range.mp (mem_filter.mp hj).1) e

theorem xs_code {D : Finset (Finset α)} {R Q : Finset α} {f} (F : Fam D R) (h : En Q f) :
    xs D R Q = ∑ j ∈ (range 6).filter (fun j => f j ∈ R), EE (code D R Q f) j := by
  rw [xs, h.sum]
  refine sum_congr rfl fun j hj => ?_
  obtain ⟨h1, h2⟩ := mem_filter.mp hj
  exact ee_code F h (mem_range.mp h1) h2

/-- A set with negative total contains only points that are members of `D`, and it is a member. -/
theorem full {D : Finset (Finset α)} {R Q : Finset α} {f} (F : Fam D R) (h : En Q f)
    (hx : xs D R Q < 0) : (∀ k ∈ Q, {k} ∈ D) ∧ Q ⊆ R ∧ Q ∈ D := by
  rw [xs_code F h] at hx
  obtain ⟨M, hM, hb⟩ := classify (code_cod F h) hx
  obtain ⟨F1, F2, _, _⟩ := facts hM hb
  have hR : Q ⊆ R := by
    intro k hk
    obtain ⟨j, hj, rfl⟩ := h.ex hk
    obtain ⟨T, _, _, k3⟩ := code_iff.mp (F2 j hj)
    have := (h.mem_emb hj _).mpr (bt_pow' j hj)
    rw [← k3] at this
    exact (mem_inter.mp this).2
  refine ⟨fun k hk => ?_, hR, ?_⟩
  · obtain ⟨j, hj, rfl⟩ := h.ex hk
    obtain ⟨T, k1, k2, k3⟩ := code_iff.mp (F2 j hj)
    rw [inter_eq_left.mpr (k2.trans hR)] at k3
    have : T = {f j} := by
      rw [k3]
      refine h.ext (h.emb_sub _) (singleton_subset_iff.mpr (h.mem hj)) fun i hi => ?_
      rw [h.mem_emb hi, mem_singleton]
      exact ⟨fun hb => by rw [bt_pow j hj i hi hb], fun e => by rw [h.inj i hi j hj e]; exact bt_pow' j hj⟩
    exact this ▸ k1
  · obtain ⟨T, k1, k2, k3⟩ := code_iff.mp F1
    rw [inter_eq_left.mpr (k2.trans hR)] at k3
    have : T = Q := by
      rw [k3]
      refine h.ext (h.emb_sub _) (Finset.Subset.refl _) fun i hi => ?_
      rw [h.mem_emb hi]
      exact ⟨fun _ => h.mem hi, fun _ => (by decide +kernel : ∀ i < 6, bt 63 i = true) i hi⟩
    exact this ▸ k1

/-- On live points the code is membership. -/
theorem code_live {D : Finset (Finset α)} {R Q : Finset α} {f} (F : Fam D R) {s : ℕ}
    (hl : ∀ k ∈ emb f s, {k} ∈ D) (hQ : emb f s ⊆ Q) : code D R Q f s = true ↔ emb f s ∈ D := by
  have hR : emb f s ⊆ R := fun k hk => F.sing (hl k hk)
  constructor
  · intro hs
    obtain ⟨T, k1, k2, k3⟩ := code_iff.mp hs
    have : T = emb f s := by
      refine Finset.Subset.antisymm (fun t ht => ?_) (k3 ▸ inter_subset_left)
      obtain ⟨r, hr, h⟩ := F.rep t
      have h1 : r ∈ emb f s := k3 ▸ mem_inter.mpr ⟨(h T k1).mp ht, hr⟩
      have := (h _ (hl r h1)).mpr (mem_singleton_self r)
      rw [mem_singleton.mp this]; exact h1
    exact this ▸ k1
  · exact fun hs => code_iff.mpr ⟨_, hs, hQ, inter_eq_left.mpr hR⟩

theorem ee_nonneg {D : Finset (Finset α)} {Q : Finset α} {k} (hk : k ∉ Q) : 0 ≤ ee D Q k := by
  rw [ee, (filter_eq_empty_iff (s := D) (p := fun T => T ⊆ Q ∧ k ∈ T)).mpr fun T _ h => hk (h.1 h.2)]
  simp


def uu (D : Finset (Finset α)) (R Q : Finset α) (k : α) : ℤ := if xs D R Q < 0 ∧ ee D Q k < 0 then 1 else 2

def GG (D : Finset (Finset α)) (R : Finset α) (q : Finset α × Finset α) : ℤ :=
  ∑ k ∈ q.1.filter (· ∈ R), uu D R q.2 k * ee D q.1 k

theorem GG_two {D : Finset (Finset α)} {R : Finset α} {q : Finset α × Finset α} (h : ¬ xs D R q.2 < 0) :
    GG D R q = 2 * xs D R q.1 := by
  rw [GG, xs, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [uu, if_neg fun h' => h h'.1]

omit [DecidableEq α] in
theorem listing (S : Finset α) (x : α) : ∃ a : ℕ → α, (∀ i < S.card, ∀ j < S.card, a i = a j → i = j) ∧
    (∀ i < S.card, a i ∈ S) ∧ ∀ k ∈ S, ∃ i < S.card, a i = k := by
  refine ⟨fun i => if h : i < S.card then (S.equivFin.symm ⟨i, h⟩ : α) else x, ?_, ?_, ?_⟩
  · intro i hi j hj e
    simp only [hi, hj, dif_pos] at e
    have := S.equivFin.symm.injective (Subtype.ext e)
    exact congrArg Fin.val this
  · intro i hi
    simp only [hi, dif_pos]
    exact (S.equivFin.symm ⟨i, hi⟩).2
  · intro k hk
    refine ⟨S.equivFin ⟨k, hk⟩, (S.equivFin ⟨k, hk⟩).2, ?_⟩
    simp

theorem listing2 {I Q : Finset α} (hIQ : I ⊆ Q) (hQ : Q.card = 6) {a : ℕ → α}
    (h1 : ∀ i < I.card, ∀ j < I.card, a i = a j → i = j) (h2 : ∀ i < I.card, a i ∈ I)
    (h3 : ∀ k ∈ I, ∃ i < I.card, a i = k) :
    ∃ f : ℕ → α, En Q f ∧ (∀ j < I.card, f j = a j) ∧ ∀ j < 6, I.card ≤ j → f j ∈ Q \ I := by
  obtain ⟨c, c1, c2, c3⟩ := listing (Q \ I) (a 0)
  have hc : (Q \ I).card = 6 - I.card := by rw [card_sdiff_of_subset hIQ, hQ]
  have hle : I.card ≤ 6 := hQ ▸ card_le_card hIQ
  rw [hc] at c1 c2 c3
  have f2 : ∀ j < 6, I.card ≤ j → (if j < I.card then a j else c (j - I.card)) ∈ Q \ I := by
    intro j hj hj'
    rw [if_neg (by omega)]
    exact c2 _ (by omega)
  refine ⟨fun j => if j < I.card then a j else c (j - I.card), ⟨?_, ?_⟩, fun j hj => if_pos hj, f2⟩
  · intro i hi j hj e
    by_cases hi' : i < I.card <;> by_cases hj' : j < I.card
    · simp only [hi', hj', if_true] at e; exact h1 i hi' j hj' e
    · exfalso
      have := f2 j hj (by omega)
      rw [← e, if_pos hi'] at this
      exact (mem_sdiff.mp this).2 (h2 i hi')
    · exfalso
      have := f2 i hi (by omega)
      rw [e, if_pos hj'] at this
      exact (mem_sdiff.mp this).2 (h2 j hj')
    · simp only [hi', hj', if_false] at e
      have := c1 _ (by omega) _ (by omega) e
      omega
  · ext k
    constructor
    · intro hk
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hk
      by_cases hj' : j < I.card
      · simp only [hj', if_true]; exact hIQ (h2 j hj')
      · exact (mem_sdiff.mp (f2 j (mem_range.mp hj) (by omega))).1
    · intro hk
      by_cases hkI : k ∈ I
      · obtain ⟨j, hj, e⟩ := h3 k hkI
        exact mem_image.mpr ⟨j, mem_range.mpr (by omega), by simp only [hj, if_true]; exact e⟩
      · obtain ⟨j, hj, e⟩ := c3 k (mem_sdiff.mpr ⟨hk, hkI⟩)
        refine mem_image.mpr ⟨I.card + j, mem_range.mpr (by omega), ?_⟩
        rw [if_neg (by omega), Nat.add_sub_cancel_left]; exact e


/-- A negative set has a centre: the members inside it without the centre have at most two points. -/
theorem centre {D : Finset (Finset α)} {R N : Finset α} (F : Fam D R) (hN : N.card = 6) (hx : xs D R N < 0) :
    N ⊆ R ∧ N ∈ D ∧ (∀ k ∈ N, {k} ∈ D) ∧ -6 ≤ xs D R N ∧
      ∃ c ∈ N, ∀ T ∈ D, T ⊆ N → c ∉ T → T.card ≤ 2 := by
  obtain ⟨f, h, _, _⟩ := listing2 (empty_subset N) hN (a := fun _ => (card_pos.mp (by omega : 0 < N.card)).choose)
    (by simp) (by simp) (by simp)
  obtain ⟨hs, hR, hND⟩ := full F h hx
  have hx' := hx
  rw [xs_code F h] at hx'
  obtain ⟨M, hM, hb⟩ := classify (code_cod F h) hx'
  have hrho : (range 6).filter (fun j => f j ∈ R) = range 6 :=
    filter_true_of_mem fun j hj => hR (h.mem (mem_range.mp hj))
  refine ⟨hR, hND, hs, ?_, ?_⟩
  · have h3 := (facts hM hb).2.2.1
    rw [xs_code F h, hrho]
    have : (0 : ℤ) ≤ (xx M : ℕ) := Int.natCast_nonneg _
    linarith
  · obtain ⟨j, hj, hj'⟩ := kc M hM
    refine ⟨f j, h.mem hj, fun T hT hTN hc => ?_⟩
    obtain ⟨s, hs', e⟩ := h.emb_surj hTN
    have h1 : code D R N f s = true := by
      rw [code_live F (fun k hk => hs k (h.emb_sub s hk)) (h.emb_sub s), e]; exact hT
    rw [hb s hs'] at h1
    have h2 : bt s j = false := by
      rw [← Bool.not_eq_true, ← h.mem_emb hj, e]; exact hc
    have h3 := hj' s hs' h1 h2
    rw [pc_card s hs'] at h3
    rw [← e]
    exact card_image_le.trans h3
end Points
section Dead
variable {α : Type*} [DecidableEq α]
theorem xs_sum (D : Finset (Finset α)) (R Q : Finset α) :
    xs D R Q = ∑ T ∈ D.filter (· ⊆ Q), (((Q ∩ R).card : ℤ) - 2 * (T ∩ R).card) := by
  have h1 : ∀ k, ee D Q k = ∑ T ∈ D.filter (· ⊆ Q), if k ∈ T then (-1 : ℤ) else 1 := by
    intro k
    rw [ee, ← filter_filter, ← filter_filter, sum_ite, sum_const, sum_const]
    simp only [nsmul_eq_mul]
    ring
  simp only [xs, h1]
  rw [sum_comm]
  refine sum_congr rfl fun T hT => ?_
  have hTQ := (mem_filter.mp hT).2
  have h2 : ∑ k ∈ Q.filter (· ∈ R), (if k ∈ T then (-1 : ℤ) else 1) =
      ∑ k ∈ Q.filter (· ∈ R), (1 - 2 * (if k ∈ T then (1 : ℤ) else 0)) :=
    sum_congr rfl fun k _ => by split_ifs <;> norm_num
  have h3 : (Q.filter (· ∈ R)).filter (· ∈ T) = T ∩ R := by
    ext k
    simp only [mem_filter, mem_inter]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hTQ h.1, h.2⟩, h.1⟩⟩
  rw [h2, sum_sub_distrib, ← mul_sum, ← sum_filter, sum_const, sum_const, h3, filter_mem_eq_inter]
  simp

theorem uu_bd (D : Finset (Finset α)) (R Q : Finset α) (k : α) : 1 ≤ uu D R Q k ∧ uu D R Q k ≤ 2 := by
  rw [uu]; split_ifs <;> norm_num

theorem uu_out {D : Finset (Finset α)} {R Q : Finset α} {k : α} (h : k ∉ Q) : uu D R Q k = 2 := by
  rw [uu, if_neg fun h' => not_lt.mpr (ee_nonneg h) h'.2]


theorem card_emb {Q : Finset α} {f} (h : En Q f) {s : ℕ} (hs : s < 64) : (emb f s).card = pc s := by
  rw [emb, card_image_of_injOn, pc_card s hs]
  intro i hi j hj e
  exact h.inj i (mem_range.mp (mem_filter.mp hi).1) j (mem_range.mp (mem_filter.mp hj).1) e

/-- A member with exactly one point which is not a member does not exist. -/
theorem nodead {D : Finset (Finset α)} {R : Finset α} (F : Fam D R) {T k} (hT : T ∈ D) (hk : k ∈ T)
    (hd : {k} ∉ D) (hl : ∀ x ∈ T, x ≠ k → {x} ∈ D) : False := by
  obtain ⟨V, hV, hkV, hm⟩ := F.atom k
  have e := hm (V ∩ T) (F.cl V hV T hT) inter_subset_left ⟨k, mem_inter.mpr ⟨hkV, hk⟩⟩
  have hVT : V ⊆ T := e ▸ inter_subset_right
  by_cases h : ∃ x ∈ V, x ≠ k
  · obtain ⟨x, hx, hxk⟩ := h
    have := hm {x} (hl x (hVT hx) hxk) (singleton_subset_iff.mpr hx) (singleton_nonempty x)
    rw [← this, mem_singleton] at hkV
    exact hxk hkV.symm
  · push Not at h
    exact hd ((eq_singleton_iff_unique_mem.mpr ⟨hkV, h⟩) ▸ hV)

theorem deadpos {D : Finset (Finset α)} {R Q : Finset α} (F : Fam D R) (hQ : Q.card = 6) {k} (hk : k ∈ Q)
    (hd : {k} ∉ D) : 0 ≤ xs D R Q := by
  by_contra h
  exact hd ((centre F hQ (not_le.mp h)).2.2.1 k hk)

def vv (z : ℤ) : ℤ := max (min z 12) (z - 12)

/-- Pair the elements of a finite set by an involution. -/
theorem pair_sum {β : Type*} [DecidableEq β] (Z : Finset β) (P : β → Prop) [DecidablePred P] (τ : β → β) (f : β → ℤ)
    (h1 : ∀ q ∈ Z, τ q ∈ Z) (h2 : ∀ q ∈ Z, τ (τ q) = q) (h3 : ∀ q ∈ Z, P (τ q) ↔ ¬ P q) :
    ∑ q ∈ Z, f q = ∑ q ∈ Z.filter P, (f q + f (τ q)) := by
  rw [sum_add_distrib, ← sum_filter_add_sum_filter_not Z P]
  congr 1
  symm
  refine sum_nbij' τ τ ?_ ?_ ?_ ?_ ?_
  · intro q hq
    obtain ⟨a, b⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨h1 q a, fun h => (h3 q a).mp h b⟩
  · intro q hq
    obtain ⟨a, b⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨h1 q a, (h3 q a).mpr b⟩
  · intro q hq; exact h2 q (mem_filter.mp hq).1
  · intro q hq; exact h2 q (mem_filter.mp hq).1
  · intro q _; rfl

/-- Exchange of `k` and `a` in a set. -/
def fl (k a : α) (S : Finset α) : Finset α := S.map (Equiv.swap k a).toEmbedding

theorem mem_fl {k a : α} {S : Finset α} {x : α} : x ∈ fl k a S ↔ Equiv.swap k a x ∈ S := by
  rw [fl, mem_map_equiv, Equiv.symm_swap]
theorem fl_card (k a : α) (S : Finset α) : (fl k a S).card = S.card := card_map _
theorem fl_fl (k a : α) (S : Finset α) : fl k a (fl k a S) = S := by
  ext x; rw [mem_fl, mem_fl, Equiv.swap_apply_self]
theorem fl_eq {k a : α} {S : Finset α} (ha : a ∈ S) (hk : k ∉ S) : fl k a S = insert k (S.erase a) := by
  have hka : k ≠ a := fun e => hk (e ▸ ha)
  ext x
  rw [mem_fl, mem_insert, mem_erase]
  by_cases h1 : x = k
  · subst h1; simp [ha]
  · by_cases h2 : x = a
    · subst h2; simp [hk, h1]
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; simp [h1, h2]
theorem mem_fl_ne {k a : α} {S : Finset α} {x : α} (h1 : x ≠ k) (h2 : x ≠ a) : x ∈ fl k a S ↔ x ∈ S := by
  rw [mem_fl, Equiv.swap_apply_of_ne_of_ne h1 h2]
theorem mem_fl_left {k a : α} {S : Finset α} : k ∈ fl k a S ↔ a ∈ S := by rw [mem_fl, Equiv.swap_apply_left]
theorem mem_fl_right {k a : α} {S : Finset α} : a ∈ fl k a S ↔ k ∈ S := by rw [mem_fl, Equiv.swap_apply_right]

/-- The halves of the cube of a matching. -/
def Hf (I U : Finset α) (ι : α → α) (q : Finset α × Finset α) : Prop :=
  q.1.card = 6 ∧ q.2.card = 6 ∧ q.1 ∩ q.2 = I ∧ q.1 ∪ q.2 = U ∧ ∀ x ∈ U \ I, (x ∈ q.1 ↔ ι x ∉ q.1)

def tf (k a : α) (q : Finset α × Finset α) : Finset α × Finset α := (fl k a q.1, fl k a q.2)

theorem Hf.not2 {I U : Finset α} {ι : α → α} {q : Finset α × Finset α} (h : Hf I U ι q) {x : α}
    (hx : x ∈ U \ I) : x ∈ q.2 ↔ x ∉ q.1 := by
  obtain ⟨_, _, h3, h4, _⟩ := h
  obtain ⟨a, b⟩ := mem_sdiff.mp hx
  rw [← h3, mem_inter] at b
  rw [← h4, mem_union] at a
  tauto

theorem Hf.flip {I U : Finset α} {ι : α → α} {q : Finset α × Finset α} (h : Hf I U ι q)
    (hι : ∀ x ∈ U \ I, ι x ∈ U \ I ∧ ι (ι x) = x) {k : α} (hk : k ∈ U \ I) : Hf I U ι (tf k (ι k) q) := by
  have hq := h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  obtain ⟨ha, hkk⟩ := hι k hk
  have sw : ∀ x ∈ U \ I, Equiv.swap k (ι k) x ∈ U \ I ∧ ι (Equiv.swap k (ι k) x) = Equiv.swap k (ι k) (ι x) := by
    intro x hx
    by_cases e1 : x = k
    · subst e1; rw [Equiv.swap_apply_left, Equiv.swap_apply_right]; exact ⟨ha, hkk⟩
    · by_cases e2 : x = ι k
      · subst e2; rw [Equiv.swap_apply_right, hkk, Equiv.swap_apply_left]; exact ⟨hk, rfl⟩
      · have e3 : ι x ≠ k := fun e => e2 (by rw [← e, (hι x hx).2])
        have e4 : ι x ≠ ι k := fun e => e1 (by rw [← (hι x hx).2, e, hkk])
        rw [Equiv.swap_apply_of_ne_of_ne e1 e2, Equiv.swap_apply_of_ne_of_ne e3 e4]; exact ⟨hx, rfl⟩
  have fixI : ∀ x, x ∉ U \ I → Equiv.swap k (ι k) x = x := fun x hx =>
    Equiv.swap_apply_of_ne_of_ne (fun e => hx (e ▸ hk)) fun e => hx (e ▸ ha)
  have hIU : I ⊆ U := by rw [← h3, ← h4]; exact inter_subset_left.trans subset_union_left
  have mI : ∀ x, Equiv.swap k (ι k) x ∈ I ↔ x ∈ I := by
    intro x
    by_cases hx : x ∈ U \ I
    · exact ⟨fun h => absurd h (mem_sdiff.mp (sw x hx).1).2, fun h => absurd h (mem_sdiff.mp hx).2⟩
    · rw [fixI x hx]
  have mU : ∀ x, Equiv.swap k (ι k) x ∈ U ↔ x ∈ U := by
    intro x
    by_cases hx : x ∈ U \ I
    · exact ⟨fun _ => (mem_sdiff.mp hx).1, fun _ => (mem_sdiff.mp (sw x hx).1).1⟩
    · rw [fixI x hx]
  refine ⟨(fl_card _ _ _).trans h1, (fl_card _ _ _).trans h2, ?_, ?_, fun x hx => ?_⟩
  · ext x
    rw [← mI x, ← h3, tf, mem_inter, mem_fl, mem_fl, mem_inter]
  · ext x
    rw [← mU x, ← h4, tf, mem_union, mem_fl, mem_fl, mem_union]
  · rw [tf, mem_fl, mem_fl, ← (sw x hx).2]
    exact h5 _ (sw x hx).1

theorem tf_tf (k a : α) (q : Finset α × Finset α) : tf k a (tf k a q) = q := by
  rw [tf, tf, fl_fl, fl_fl]

theorem vv_nonneg {z : ℤ} (h : 0 ≤ z) : 0 ≤ vv z := by rw [vv]; omega
theorem vv_low {z : ℤ} (h : -12 ≤ z) : -12 ≤ vv z := by rw [vv]; omega
theorem vv_two {z : ℤ} (h : 1 ≤ z) : 2 ≤ vv (2 * z) := by rw [vv]; omega
theorem vv_four {z : ℤ} (h : 2 ≤ z) : 4 ≤ vv (2 * z) := by rw [vv]; omega

theorem Hf.swap {I U : Finset α} {ι : α → α} {q : Finset α × Finset α}
    (h : Hf I U ι q) (hι : ∀ x ∈ U \ I, ι x ∈ U \ I ∧ ι (ι x) = x) : Hf I U ι (q.2, q.1) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h2, h1, by rw [inter_comm, h3], by rw [union_comm, h4], fun x hx => ?_⟩
  have hn1 := Hf.not2 ⟨h1, h2, h3, h4, h5⟩ hx
  have hn2 := Hf.not2 ⟨h1, h2, h3, h4, h5⟩ (hι x hx).1
  rw [hn1, hn2]
  exact not_iff_not.mpr (h5 x hx)


end Dead
end OMA.OneInactive

-- Local bounds and matching argument for one inactive point.
-- Credit: @Aranduil

namespace OMA.OneInactive
open Finset

/-- Two binary indicators on the three varying points count adjacency to just
one common point. Their expected squared imbalance is bounded by the rarer colour. -/
def rebate (p r : ℕ) : ℤ :=
  ((p : ℤ) - r)^2 - min ((p : ℤ) + r) (6 - p - r)

def splitCost (p : ℕ) : ℤ := if p = 1 ∨ p = 2 then 2 else 0
def single (k p q : ℕ) : ℤ :=
  if p = 0 then (if q = 3 then -1 else 0) else
  (if p = 1 then 4 else 6) + if k = 1 then 4 else 0

def lower (k p q z r : ℕ) : ℤ :=
  if z = 0 then
    if r = 0 then splitCost p + splitCost q
    else if r = 1 then single k p q else single 2 q p
  else if r = 0 then (if k = 1 then 8 else 12) - 6 * (p + (q : ℤ))
  else if z = r then 4 * (k + (2 : ℤ) - p - q)
  else if p + q = 3 then -9 else -2

def valid (k p q z : ℕ) : Prop :=
  p + q ≤ 3 ∧ (z = 0 ∨ z = 1 ∧ q = 0 ∧ k ≤ p ∨ z = 2 ∧ k = 2 ∧ p = 0 ∧ 2 ≤ q)

instance (k p q z : ℕ) : Decidable (valid k p q z) := by unfold valid; infer_instance

def checkPair (k p q z r s w : ℕ) : Bool :=
  !(decide (valid k p q z)) || !(decide (valid k r s w)) ||
  decide (0 ≤ lower k p q z w + lower k r s w z + 2 * (rebate p r + rebate q s))

set_option maxHeartbeats 5000000 in
theorem rebate_ok : ∀ k < 2, ∀ p < 4, ∀ q < 4, ∀ z < 3,
    ∀ r < 4, ∀ s < 4, ∀ w < 3, checkPair (k+1) p q z r s w = true := by
  have h : (List.range 2).all (fun k => (List.range 4).all (fun p =>
      (List.range 4).all (fun q => (List.range 3).all (fun z =>
      (List.range 4).all (fun r => (List.range 4).all (fun s =>
      (List.range 3).all (fun w => checkPair (k+1) p q z r s w))))))) = true := by
    decide +kernel
  simpa only [List.all_eq_true, List.mem_range] using h

/-- The window is encoded with the two common labels first and the point
matched to the inactive label third. -/
def shape (b : ℕ → Bool) : ℕ :=
  if b 3 && b 5 && b 7 then if b 6 then 2 else 1 else 0

def edge (b : ℕ → Bool) (i j : ℕ) : ℕ :=
  if b i && !b j then 1 else 0

def plusCount (b : ℕ → Bool) := edge b 9 10 + edge b 17 18 + edge b 33 34
def minusCount (b : ℕ → Bool) := edge b 10 9 + edge b 18 17 + edge b 34 33

lemma both_le (b : ℕ → Bool) : plusCount b + minusCount b ≤ 3 := by
  have E (i j : ℕ) : edge b i j + edge b j i ≤ 1 := by
    unfold edge
    cases b i <;> cases b j <;> decide
  unfold plusCount minusCount
  have := E 9 10
  have := E 17 18
  have := E 33 34
  omega

def wt (i z : ℕ) : ℤ := if z = i ∨ z = 3 then 1 else 2

def dropTerm (z t : ℕ) : ℤ :=
  if bt t 2 then 0 else
    2 * (5 - 2 * (pc t : ℤ)) -
      (if z = 1 ∨ z = 3 then (if bt t 0 then -1 else 1) else 0) -
      (if z = 2 ∨ z = 3 then (if bt t 1 then -1 else 1) else 0)

def smallVal (b : ℕ → Bool) (z : ℕ) : ℤ :=
  ∑ t ∈ range 64, if b t then dropTerm z t else 0

def total (b : ℕ → Bool) : ℤ :=
  ∑ t ∈ range 64, if b t then (6 - 2 * (pc t : ℤ)) else 0

def discount (b : ℕ → Bool) : ℕ :=
  if total b < 0 then (if EE b 0 < 0 then 1 else 0) + (if EE b 1 < 0 then 2 else 0) else 0

def retained (b : ℕ → Bool) (z : ℕ) : ℤ := vv (2 * total b) + vv (smallVal b z)

def priced (b : ℕ → Bool) : Prop :=
  valid (shape b) (plusCount b) (minusCount b) (discount b) ∧
  ∀ z ≤ shape b, lower (shape b) (plusCount b) (minusCount b) (discount b) z ≤ retained b z

lemma mono_vv {a b : ℤ} (h : a ≤ b) : vv a ≤ vv b := by unfold vv; omega

end OMA.OneInactive

namespace OMA.OneInactive
open Finset

def foldVal (b : ℕ → Bool) (f : ℕ → ℤ) : ℤ :=
  ord.foldr (fun s a => cond (b s) (f s + a) a) 0

lemma foldVal_eq (b : ℕ → Bool) (f : ℕ → ℤ) :
    foldVal b f = ∑ t ∈ range 64, if b t then f t else 0 := by
  have E (l : List ℕ) (hl : l.Nodup) :
      l.foldr (fun s a => cond (b s) (f s + a) a) 0 =
      ∑ t ∈ l.toFinset, if b t then f t else 0 := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      obtain ⟨h1, h2⟩ := List.nodup_cons.mp hl
      rw [List.foldr_cons, ih h2, List.toFinset_cons, sum_insert (by simpa using h1)]
      cases b a <;> simp
  rw [foldVal, E ord ord_nd, ord_fin]

def fSmall (b : ℕ → Bool) (z : ℕ) := foldVal b (dropTerm z)
def fTotal (b : ℕ → Bool) := foldVal b fun s => 6 - 2 * (pc s : ℤ)
def fEE (b : ℕ → Bool) (j : ℕ) := foldVal b fun s => if bt s j then -1 else 1

@[simp] lemma fSmall_eq (b z) : fSmall b z = smallVal b z := foldVal_eq _ _
@[simp] lemma fTotal_eq (b) : fTotal b = total b := foldVal_eq _ _
@[simp] lemma fEE_eq (b j) : fEE b j = EE b j := foldVal_eq _ _

def minimum5 (z : ℕ) (b : ℕ → Bool) : ℤ :=
  let p := plusCount b
  let q := minusCount b
  if z = 0 then splitCost p + splitCost q
  else if b 3 then
    if z = 1 then single 2 p q else if z = 2 then single 2 q p else -4
  else -4

def lowTest (z : ℕ) (M : ℕ) : Bool :=
  decide (minimum5 z (bt M) ≤ fSmall (bt M) z)

def allowed5 (t : ℕ) := !(bt t 2) && Nat.ble (pc t) 1
def other5 (t : ℕ) := !(bt t 2) && Nat.ble 2 (pc t)
def u5 (z : ℕ) := if z = 3 then 4 else 0
def v5 (z : ℕ) := if z = 3 then 0 else if z = 0 then 4 else 6
def search5 (z : ℕ) :=
  run (fun t => (dropTerm z t).toNat) (fun t => (-dropTerm z t).toNat)
    (lowTest z) allowed5 other5 (u5 z) (v5 z)

set_option maxHeartbeats 60000000 in
theorem check5 : ∀ z < 4, search5 z = true := by decide +kernel

lemma search_value (f : ℕ → ℤ) (b : ℕ → Bool) :
    valf (fun t => (f t).toNat) (fun t => (-f t).toNat) b =
      ∑ t ∈ range 64, if b t then f t else 0 := by
  unfold valf
  refine sum_congr rfl fun s _ => ?_
  dsimp only
  split_ifs <;> omega

lemma bound5 (b : ℕ → Bool) (z : ℕ) (_hz : z < 4) :
    minimum5 z b ≤ (v5 z : ℤ) - u5 z := by
  unfold minimum5 splitCost single v5 u5
  dsimp
  split_ifs <;> omega

lemma small_bound {b : ℕ → Bool} (hc : ∀ s t, b s = true → b t = true → b (Nat.land s t) = true)
    (hs : ∀ t < 64, pc t ≤ 1 → b t = true) (z : ℕ) (hz : z < 4) :
    minimum5 z b ≤ smallVal b z := by
  have H := check5 z hz
  unfold search5 at H
  have hK (t : ℕ) (h : bt t 2 = true) : (-dropTerm z t).toNat ≤ (dropTerm z t).toNat := by
    simp [dropTerm, h]
  have h0 (t : ℕ) (ht : t < 64) (h : allowed5 t = true) : b t = true :=
    by simp only [allowed5, Bool.and_eq_true, ble_iff] at h; exact hs t ht h.2
  have h1 (t : ℕ) (_ : t < 64) (_ : b t = true) :
      allowed5 t = true ∨ other5 t = true ∨ bt t 2 = true := by
    simp only [allowed5, other5, Bool.and_eq_true, ble_iff]
    cases bt t 2 <;> simp <;> omega
  rcases run_sound H hc hK h0 h1 with h | ⟨M, hM, h⟩
  · rw [search_value] at h
    have := bound5 b z hz
    unfold smallVal
    omega
  · have eq (s : ℕ) (hs : s < 64) (h2 : bt s 2 = false) : b s = bt M s := by
      rw [Bool.eq_iff_iff]
      exact ⟨fun a => ((h s hs).2 a).resolve_right (by simp [h2]), (h s hs).1⟩
    have E (s : ℕ) (hs : s < 64 ∧ bt s 2 = false) := eq s hs.1 hs.2
    have E₁ : minimum5 z b = minimum5 z (bt M) := by
      unfold minimum5 plusCount minusCount edge
      rw [E 3 (by decide), E 9 (by decide), E 10 (by decide), E 17 (by decide),
        E 18 (by decide), E 33 (by decide), E 34 (by decide)]
    have E₂ : smallVal b z = smallVal (bt M) z := by
      unfold smallVal
      refine sum_congr rfl fun s hs => ?_
      cases es : bt s 2 with
      | false => rw [eq s (mem_range.mp hs) es]
      | true => simp [dropTerm, es]
    rw [E₁, E₂, ← fSmall_eq]
    exact of_decide_eq_true hM

end OMA.OneInactive

namespace OMA.OneInactive
open Finset

/-- Here the three fixed points span two pairs and a triple, with the
exceptional pair missing. Intersecting with the triple rules out a full
projection class of possible sets, making the local search small. -/
def cost1 (t : ℕ) : ℤ := 2 * (6 - 2 * (pc t : ℤ)) + dropTerm 1 t
def first1 (t : ℕ) := Nat.ble (pc t) 1 || (Nat.blt t 8 && !(Nat.beq t 6))
def rest1 (t : ℕ) := !first1 t && !(Nat.beq (Nat.land t 7) 6)
def test1 (M : ℕ) := decide (fTotal (bt M) < 0 ∨
    single 1 (plusCount (bt M)) (minusCount (bt M)) ≤ 2 * fTotal (bt M) + fSmall (bt M) 1)

set_option maxHeartbeats 60000000 in
theorem check1 : run (fun t => (cost1 t).toNat) (fun t => (-cost1 t).toNat)
    test1 first1 rest1 0 10 = true := by decide +kernel

lemma first1_cases : ∀ t < 64, first1 t = true → pc t ≤ 1 ∨ t = 3 ∨ t = 5 ∨ t = 7 := by
  decide +kernel

lemma one_bound {b : ℕ → Bool} (hc : ∀ s t, b s = true → b t = true → b (Nat.land s t) = true)
    (hs : ∀ t < 64, pc t ≤ 1 → b t = true) (hk : shape b = 1) (hx : 0 ≤ total b) :
    single 1 (plusCount b) (minusCount b) ≤ 2 * total b + smallVal b 1 := by
  have E : b 3 = true ∧ b 5 = true ∧ b 7 = true ∧ b 6 = false := by
    unfold shape at hk
    cases e3 : b 3 <;> cases e5 : b 5 <;> cases e7 : b 7 <;> cases e6 : b 6 <;>
      simp [e3, e5, e7, e6] at *
  obtain ⟨e3,e5,e7,e6⟩ := E
  have h0 (t : ℕ) (ht : t < 64) (h : first1 t = true) : b t = true := by
    rcases first1_cases t ht h with h | rfl | rfl | rfl
    · exact hs t ht h
    · exact e3
    · exact e5
    · exact e7
  have h1 (t : ℕ) (_ : t < 64) (hb : b t = true) : first1 t = true ∨ rest1 t = true ∨ False := by
    have ne : Nat.land t 7 ≠ 6 := by
      intro he
      have := hc t 7 hb e7
      rw [he,e6] at this
      contradiction
    have ne' : Nat.beq (Nat.land t 7) 6 = false := by
      rw [← Bool.not_eq_true, beq_iff']
      exact ne
    unfold rest1
    rw [ne']
    cases first1 t <;> simp
  rcases run_sound (K := fun _ => False) check1 hc (fun _ h => h.elim) h0 h1 with h | ⟨M, hM, h⟩
  · rw [search_value] at h
    have E₀ : (∑ t ∈ range 64, if b t then cost1 t else 0) = 2 * total b + smallVal b 1 := by
      rw [total, smallVal, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun t _ => ?_
      unfold cost1
      split_ifs <;> ring
    rw [E₀] at h
    unfold single
    split_ifs <;> omega
  · have eq (s : ℕ) (hs : s < 64) : b s = bt M s :=
      Bool.eq_iff_iff.mpr ⟨fun a => ((h s hs).2 a).resolve_right id, (h s hs).1⟩
    have E₁ : plusCount b = plusCount (bt M) ∧ minusCount b = minusCount (bt M) := by
      unfold plusCount minusCount edge
      rw [eq 9 (by decide), eq 10 (by decide), eq 17 (by decide), eq 18 (by decide),
        eq 33 (by decide), eq 34 (by decide)]
      exact ⟨rfl,rfl⟩
    have E₂ : total b = total (bt M) := by
      refine sum_congr rfl fun s hs => ?_
      rw [eq s (mem_range.mp hs)]
    have E₃ : smallVal b 1 = smallVal (bt M) 1 := by
      refine sum_congr rfl fun s hs => ?_
      rw [eq s (mem_range.mp hs)]
    simp only [test1, decide_eq_true_eq, fTotal_eq, fSmall_eq, ← E₂, ← E₃, ← E₁.1, ← E₁.2] at hM
    exact hM.resolve_left (not_lt.mpr hx)

end OMA.OneInactive

namespace OMA.OneInactive
open Finset

def direction (b : ℕ → Bool) : Prop := b 6 = true → b 5 = true

def external (b : ℕ → Bool) : Prop :=
  ∃ j < 6, 3 ≤ j ∧ ∀ t < 64, b t = true → bt t j = false → pc t ≤ 2

def fDisc (b : ℕ → Bool) : ℕ :=
  (if fEE b 0 < 0 then 1 else 0) + (if fEE b 1 < 0 then 2 else 0)

def fRet (b : ℕ → Bool) (z : ℕ) : ℤ := vv (2 * fTotal b) + vv (fSmall b z)

def checkNeg (M : ℕ) : Bool :=
  let b := bt M
  (b 6 && !b 5) ||
    if shape b = 0 then
      (List.range 4).all (fun z => decide (4 ≤ fRet b z)) ||
      (List.range 6).any (fun j => decide (3 ≤ j) && (List.range 64).all (fun t =>
        decide (b t = true → bt t j = false → pc t ≤ 2)))
    else
      decide (valid (shape b) (plusCount b) (minusCount b) (fDisc b)) &&
      (List.range 3).all (fun z => decide (z ≤ shape b →
        lower (shape b) (plusCount b) (minusCount b) (fDisc b) z ≤ fRet b z))

set_option maxHeartbeats 60000000 in
theorem testedNeg : tab.all checkNeg = true := by decide +kernel

end OMA.OneInactive

namespace OMA.OneInactive
open Finset

lemma sum_total {b} (h : Cod b (range 6)) : ∑ j ∈ range 6, EE b j = total b := by
  rw [h.sum, card_range, total]
  norm_num

lemma shape_le (b) : shape b ≤ 2 := by unfold shape; split_ifs <;> omega
lemma discount_le (b) : discount b ≤ 3 := by unfold discount; split_ifs <;> omega

lemma negative_case {b} (h : Cod b (range 6)) (hd : direction b) (hx : total b < 0) :
    (shape b = 0 → (∀ z < 4, 4 ≤ retained b z) ∨ external b) ∧
    (shape b ≠ 0 → priced b) := by
  obtain ⟨M, hM, hm⟩ := classify h (by rwa [sum_total h])
  have H := List.all_eq_true.mp testedNeg M hM
  have E₀ : shape (bt M) = shape b := by
    unfold shape
    rw [hm 3 (by decide), hm 5 (by decide), hm 6 (by decide), hm 7 (by decide)]
  have E₁ : plusCount (bt M) = plusCount b ∧ minusCount (bt M) = minusCount b := by
    unfold plusCount minusCount edge
    rw [hm 9 (by decide), hm 10 (by decide), hm 17 (by decide), hm 18 (by decide),
      hm 33 (by decide), hm 34 (by decide)]
    exact ⟨rfl,rfl⟩
  have E₂ : total (bt M) = total b := by
    unfold total
    refine sum_congr rfl fun s hs => ?_
    rw [hm s (mem_range.mp hs)]
  have E₃ (z) : smallVal (bt M) z = smallVal b z := by
    unfold smallVal
    refine sum_congr rfl fun s hs => ?_
    rw [hm s (mem_range.mp hs)]
  have E₄ (j) : EE (bt M) j = EE b j := by
    unfold EE
    refine sum_congr rfl fun s hs => ?_
    rw [hm s (mem_range.mp hs)]
  have E₅ : fDisc (bt M) = discount b := by simp only [fDisc, discount, fEE_eq, E₄, if_pos hx]
  have E₆ (z) : fRet (bt M) z = retained b z := by
    simp only [retained, fRet, fTotal_eq, fSmall_eq, E₂, E₃]
  have E₇ : (bt M 6 && !bt M 5) = false := by
    rw [← hm 6 (by decide), ← hm 5 (by decide)]
    cases e6 : b 6 with
    | false => rfl
    | true => rw [hd e6]; rfl
  simp only [checkNeg, E₇, Bool.false_or, E₀, E₁.1, E₁.2, E₅, E₆] at H
  constructor
  · intro hk
    simp only [if_pos hk, Bool.or_eq_true, List.all_eq_true, List.mem_range, List.any_eq_true,
      decide_eq_true_eq, Bool.and_eq_true] at H
    rcases H with h1 | ⟨j,hj,h3,hc⟩
    · exact Or.inl h1
    right
    refine ⟨j,hj,h3,fun s hs hb => hc s hs ?_⟩
    rwa [← hm s hs]
  · intro hk
    simp only [if_neg hk, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at H
    exact ⟨H.1, fun z hz => H.2 z (by have := shape_le b; omega) hz⟩

lemma generic_small {b} (h : Cod b (range 6)) (hs : ∀ t < 64, pc t ≤ 1 → b t = true)
    (z : ℕ) (hz : z < 4) : -4 ≤ smallVal b z ∧ (z = 0 → 0 ≤ smallVal b z) := by
  have m := small_bound h.cl hs z hz
  unfold minimum5 splitCost single at m
  dsimp only at m
  split_ifs at m <;> omega

lemma positive_case {b} (h : Cod b (range 6)) (hs : ∀ t < 64, pc t ≤ 1 → b t = true)
    (hx : 0 ≤ total b) (hk : shape b ≠ 0) : priced b := by
  have he : discount b = 0 := by rw [discount, if_neg (not_lt.mpr hx)]
  have hb : b 3 = true := by
    by_contra ht
    have := Bool.eq_false_iff.mpr ht
    simp [shape,this] at hk
  refine ⟨⟨both_le b, Or.inl he⟩, fun z hz => ?_⟩
  have hs2 := shape_le b
  have m := small_bound h.cl hs z (by omega)
  simp only [minimum5, hb, if_true] at m
  unfold retained
  rw [he]
  have pp := vv_nonneg (show 0 ≤ 2 * total b by omega)
  have h2 : z ≤ 2 := hz.trans hs2
  interval_cases z
  · change splitCost (plusCount b) + splitCost (minusCount b) ≤ _
    simp only [if_true] at m
    unfold vv splitCost at *
    split_ifs <;> omega
  · change single (shape b) (plusCount b) (minusCount b) ≤ _
    simp only [one_ne_zero, if_false, if_true] at m
    by_cases h1 : shape b = 1
    · have h2 := one_bound h.cl hs h1 hx
      rw [h1]
      unfold single vv at *
      split_ifs at * <;> omega
    · rw [show shape b = 2 by omega]
      unfold single vv at *
      split_ifs at * <;> omega
  · change single 2 (minusCount b) (plusCount b) ≤ _
    norm_num at m
    unfold single vv at *
    split_ifs at * <;> omega

end OMA.OneInactive

namespace OMA.OneInactive
open Finset

structure Ready (b : ℕ → Bool) : Prop where
  cod : Cod b (range 6)
  sing : ∀ t < 64, pc t ≤ 1 → b t = true
  order : direction b

lemma Ready.pr {b : ℕ → Bool} (h : Ready b) (hk : shape b ≠ 0) : priced b :=
  if hx : total b < 0 then (negative_case h.cod h.order hx).2 hk
  else positive_case h.cod h.sing (not_lt.mp hx) hk

lemma priced_pair {b u : ℕ → Bool} (h : Ready b) (hu : Ready u) (hk : shape b ≠ 0)
    (he : shape u = shape b) :
    0 ≤ retained b (discount u) + retained u (discount b) +
      2 * (rebate (plusCount b) (plusCount u) + rebate (minusCount b) (minusCount u)) := by
  obtain ⟨hb1, hb2⟩ := h.pr hk
  obtain ⟨hu1, hu2⟩ := hu.pr (he ▸ hk)
  rw [he] at hu1 hu2
  have sk := shape_le b
  have bp := hb1.1
  have up := hu1.1
  have le1 : discount b ≤ shape b := by rcases hb1.2 with a|a|a <;> omega
  have le2 : discount u ≤ shape b := by rcases hu1.2 with a|a|a <;> omega
  have h0 := rebate_ok (shape b - 1) (by omega) (plusCount b) (by omega) (minusCount b) (by omega)
    (discount b) (by omega) (plusCount u) (by omega) (minusCount u) (by omega) (discount u) (by omega)
  rw [show shape b - 1 + 1 = shape b by omega] at h0
  simp only [checkPair, decide_eq_true hb1, decide_eq_true hu1, Bool.not_true, Bool.false_or,
    decide_eq_true_eq] at h0
  exact h0.trans (add_le_add_left (add_le_add (hb2 _ le2) (hu2 _ le1)) _)

def bank (b : ℕ → Bool) : ℤ := if total b < 0 then 4 else 0
def harvest (b u : ℕ → Bool) : ℤ := retained b (discount u) + bank u - bank b

/-- If the three fixed points do not have a usable centre, the deficit
of each exposed window can be charged to a single neighbouring window. -/
lemma free_row {b u : ℕ → Bool} (h : Ready b) (hk : shape b = 0) :
    (30 ≤ total b → 48 ≤ harvest b u) ∧
    (0 ≤ harvest b u ∨ -16 ≤ harvest b u ∧ total b < 0 ∧ external b) := by
  have hx : -6 ≤ total b := by
    by_cases hn : total b < 0
    · obtain ⟨M, hM, hm⟩ := classify h.cod (by rwa [sum_total h.cod])
      have H := (facts hM hm).2.2.1
      rw [sum_total h.cod] at H
      omega
    · omega
  have hg : 0 ≤ vv (smallVal b (discount u)) + bank u := by
    obtain ⟨a,c⟩ := generic_small h.cod h.sing _ (Nat.lt_succ_of_le (discount_le u))
    by_cases hu : total u < 0
    · rw [bank, if_pos hu]
      unfold vv
      omega
    · rw [bank, if_neg hu, add_zero]
      exact vv_nonneg (c (by rw [discount, if_neg hu]))
  constructor
  · intro hm
    rw [harvest, retained, show bank b = 0 by rw [bank, if_neg (by omega : ¬total b < 0)]]
    have : 48 ≤ vv (2 * total b) := by unfold vv; omega
    omega
  by_cases hn : total b < 0
  · rw [harvest, show bank b = 4 by rw [bank, if_pos hn]]
    rcases (negative_case h.cod h.order hn).1 hk with hl | he
    · have hL := hl (discount u) (Nat.lt_succ_of_le (discount_le u))
      have : 0 ≤ bank u := by unfold bank; split <;> omega
      exact Or.inl (by omega)
    · have hl := vv_low (z := 2 * total b) (by omega)
      exact Or.inr ⟨by unfold retained; omega, hn, he⟩
  · left
    rw [harvest, retained, show bank b = 0 by rw [bank, if_neg hn]]
    have := vv_nonneg (z := 2 * total b) (by omega)
    omega

end OMA.OneInactive

namespace OMA.OneInactive
open Finset
variable {α : Type*} [DecidableEq α]

def core3 (c d a : α) : Finset α := {c,d,a}

structure Frame (D : Finset (Finset α)) (R : Finset α) (c d a : α) : Prop where
  fam : Fam D R
  cd : c ≠ d
  ca : c ≠ a
  da : d ≠ a
  order : ({d,a} : Finset α) ∈ D → ({c,a} : Finset α) ∈ D

structure Window (D : Finset (Finset α)) (R : Finset α) (c d a : α) (Q : Finset α) (b : ℕ → Bool) : Prop where
  frame : Frame D R c d a
  hs : ∀ i ∈ Q, {i} ∈ D
  enc : ∃ f, En Q f ∧ f 0 = c ∧ f 1 = d ∧ f 2 = a ∧ b = code D R Q f

variable {D : Finset (Finset α)} {R Q : Finset α} {c d a : α} {b : ℕ → Bool}

lemma Frame.card (H : Frame D R c d a) : (core3 c d a).card = 3 := by
  simp [core3,H.cd,H.ca,H.da]

lemma Frame.window (H : Frame D R c d a) (hq : Q.card = 6) (incl : core3 c d a ⊆ Q)
    (hs : ∀ i ∈ Q, {i} ∈ D) : ∃ b, Window D R c d a Q b := by
  let l : ℕ → α := fun j => if j = 0 then c else if j = 1 then d else a
  have E : ∀ i < (core3 c d a).card, ∀ j < (core3 c d a).card, l i = l j → i = j := by
    rw [H.card]
    intro i hi j hj
    interval_cases i <;> interval_cases j <;> simp [l,H.cd,H.ca,H.da,H.cd.symm,H.ca.symm,H.da.symm]
  have F : ∀ i < (core3 c d a).card, l i ∈ core3 c d a := by
    rw [H.card]
    intro i hi
    interval_cases i <;> simp [l,core3]
  have G : ∀ k ∈ core3 c d a, ∃ i < (core3 c d a).card, l i = k := by
    rw [H.card]
    simp only [core3,mem_insert,mem_singleton]
    rintro k (rfl|rfl|rfl)
    · exact ⟨0,by decide,rfl⟩
    · exact ⟨1,by decide,rfl⟩
    · exact ⟨2,by decide,rfl⟩
  obtain ⟨f,h,hf,-⟩ := listing2 incl hq E F G
  rw [H.card] at hf
  exact ⟨_,H,hs,f,h,hf 0 (by decide),hf 1 (by decide),hf 2 (by decide),rfl⟩

lemma Window.sub (W : Window D R c d a Q b) : Q ⊆ R :=
  fun x hx => W.frame.fam.sing (W.hs x hx)

lemma Window.full (W : Window D R c d a Q b) {f} (h : En Q f) :
    (range 6).filter (fun j => f j ∈ R) = range 6 :=
  filter_true_of_mem fun _j hj => W.sub (h.mem (mem_range.mp hj))

lemma Window.cod (W : Window D R c d a Q b) : Cod b (range 6) := by
  obtain ⟨f,h,-,-,-,rfl⟩ := W.enc
  simpa only [W.full h] using code_cod W.frame.fam h

lemma Window.live (W : Window D R c d a Q b) {f} (h : En Q f) (s : ℕ) :
    code D R Q f s = true ↔ emb f s ∈ D :=
  code_live W.frame.fam (fun k hk => W.hs k (h.emb_sub s hk)) (h.emb_sub s)

lemma Window.val (W : Window D R c d a Q b) : xs D R Q = total b := by
  obtain ⟨f,h,-,-,-,rfl⟩ := W.enc
  rw [xs_code W.frame.fam h, W.full h, sum_total W.cod]

def layout (D : Finset (Finset α)) (c d a : α) : ℕ :=
  if ({c,d} : Finset α) ∈ D ∧ ({c,a} : Finset α) ∈ D ∧ core3 c d a ∈ D then
    if ({d,a} : Finset α) ∈ D then 2 else 1 else 0

lemma Window.form (W : Window D R c d a Q b) : shape b = layout D c d a ∧ direction b := by
  obtain ⟨f,h,h0,h1,h2,rfl⟩ := W.enc
  have e3 : emb f 3 = {c,d} := by
    rw [emb, show (range 6).filter (fun i => bt 3 i = true) = {0,1} by decide]
    simp [h0,h1]
  have e5 : emb f 5 = {c,a} := by
    rw [emb, show (range 6).filter (fun i => bt 5 i = true) = {0,2} by decide]
    simp [h0,h2]
  have e6 : emb f 6 = {d,a} := by
    rw [emb, show (range 6).filter (fun i => bt 6 i = true) = {1,2} by decide]
    simp [h1,h2]
  have e7 : emb f 7 = core3 c d a := by
    rw [emb, show (range 6).filter (fun i => bt 7 i = true) = {0,1,2} by decide]
    simp [core3,h0,h1,h2]
  simp only [shape, layout, direction, Bool.and_eq_true, W.live h, e3,e5,e6,e7, and_assoc]
  exact ⟨trivial,W.frame.order⟩

lemma Window.ready (W : Window D R c d a Q b) : Ready b := by
  refine ⟨W.cod, ?_, W.form.2⟩
  obtain ⟨f,h,-,-,-,rfl⟩ := W.enc
  intro t ht hp
  rw [W.live h]
  have bound : (emb f t).card ≤ 1 := (card_emb h ht).le.trans hp
  by_cases he : emb f t = ∅
  · rw [he]; exact W.frame.fam.zero
  obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr he
  have hcard : (emb f t).card = 1 := le_antisymm bound (card_pos.mpr ⟨x,hx⟩)
  obtain ⟨i,hi⟩ := card_eq_one.mp hcard
  rw [hi]
  exact W.hs i (h.emb_sub t (hi ▸ mem_singleton_self i))

lemma Window.large (W : Window D R c d a Q b) (he : external b) (hx : total b < 0) :
    ∃ k ∈ Q \ core3 c d a, ∀ T ∈ D, k ∉ T → (Q ∩ T).card ≤ 2 := by
  obtain ⟨f,h,h0,h1,h2,rfl⟩ := W.enc
  obtain ⟨j,hj,h3,H⟩ := he
  have hD : Q ∈ D := (centre W.frame.fam (by
    rw [← h.img, card_image_of_injOn,card_range]
    exact fun i hi k hk => h.inj i (mem_range.mp hi) k (mem_range.mp hk)) (W.val.trans_lt hx)).2.1
  refine ⟨f j, mem_sdiff.mpr ⟨h.mem hj, ?_⟩,fun T hT hn => ?_⟩
  · simp only [core3, mem_insert, mem_singleton]
    rintro (e|e|e)
    · have := h.inj _ hj 0 (by decide) (e.trans h0.symm); omega
    · have := h.inj _ hj 1 (by decide) (e.trans h1.symm); omega
    · have := h.inj _ hj 2 (by decide) (e.trans h2.symm); omega
  · obtain ⟨s,hs,es⟩ := h.emb_surj (show Q ∩ T ⊆ Q from inter_subset_left)
    have hS : code D R Q f s = true := (W.live h _).mpr (es ▸ W.frame.fam.cl Q hD T hT)
    have hJ : bt s j = false := by
      rw [← Bool.not_eq_true, ← h.mem_emb hj,es]
      exact fun q => hn (mem_inter.mp q).2
    rw [← es,card_emb h hs]
    exact H s hs hS hJ
end OMA.OneInactive

namespace OMA.OneInactive
open Finset
variable {α : Type*} [DecidableEq α]
variable {D : Finset (Finset α)} {R Q : Finset α} {c d a : α} {b : ℕ → Bool}

def colour (D : Finset (Finset α)) (c d : α) (W : Finset α) :=
  W.filter (fun k => ({c,k} : Finset α) ∈ D ∧ ({d,k} : Finset α) ∉ D)

lemma Window.count (h : Window D R c d a Q b) {V : Finset α}
    (hV : ∀ i ∈ Q, i ∈ V ↔ i ∉ core3 c d a) :
    plusCount b = (Q ∩ colour D c d V).card ∧ minusCount b = (Q ∩ colour D d c V).card := by
  obtain ⟨f,H,h0,h1,h2,rfl⟩ := h.enc
  have E (A : Finset α) : (Q ∩ A).card =
      ∑ i ∈ range 6, if f i ∈ A then 1 else 0 := by
    rw [← filter_mem_eq_inter, ← H.img, filter_image, card_image_of_injOn, ← sum_filter]
    · simp
    · exact fun i hi j hj => H.inj i (mem_range.mp (mem_filter.mp hi).1)
        j (mem_range.mp (mem_filter.mp hj).1)
  have V0 : f 0 ∉ V := fun hx =>
    (hV _ (H.mem (by decide : 0 < 6))).mp hx (by simp [core3,h0])
  have V1 : f 1 ∉ V := fun hx =>
    (hV _ (H.mem (by decide : 1 < 6))).mp hx (by simp [core3,h1])
  have V2 : f 2 ∉ V := fun hx =>
    (hV _ (H.mem (by decide : 2 < 6))).mp hx (by simp [core3,h2])
  have V3 (j) (hj : j < 6) (hj3 : 3 ≤ j) : f j ∈ V := by
    rw [hV _ (H.mem hj)]
    simp only [core3,mem_insert,mem_singleton]
    rintro (e|e|e)
    · have := H.inj _ hj 0 (by decide) (e.trans h0.symm); omega
    · have := H.inj _ hj 1 (by decide) (e.trans h1.symm); omega
    · have := H.inj _ hj 2 (by decide) (e.trans h2.symm); omega
  have A (s i j : ℕ) (e : (range 6).filter (fun k => bt s k = true) = {i,j}) :
      code D R Q f s = true ↔ ({f i,f j} : Finset α) ∈ D := by
    rw [h.live H,emb,e]
    simp
  have A0 := A 9 0 3 (by decide)
  have A1 := A 10 1 3 (by decide)
  have A2 := A 17 0 4 (by decide)
  have A3 := A 18 1 4 (by decide)
  have A4 := A 33 0 5 (by decide)
  have A5 := A 34 1 5 (by decide)
  rw [← h0, ← h1]
  rw [E, E]
  simp only [plusCount, minusCount, edge, Bool.and_eq_true, Bool.not_eq_true',
    ← Bool.not_eq_true, sum_range_succ, sum_range_zero, colour, mem_filter, V0,V1,V2,
    V3 3 (by decide) (by decide), V3 4 (by decide) (by decide), V3 5 (by decide) (by decide),
    A0,A1,A2,A3,A4,A5,false_and,true_and,if_false,zero_add,and_self]

end OMA.OneInactive

namespace OMA.OneInactive
open Finset
variable {α : Type*} [DecidableEq α]
variable {D : Finset (Finset α)} {R Q Y : Finset α} {c d a : α} {b : ℕ → Bool}

def sgn (T : Finset α) (j : α) : ℤ := if j ∈ T then -1 else 1

def subrow (z : ℕ) (c d : α) (T : Finset α) : ℤ :=
  2 * (5 - 2 * (T.card : ℤ))
  - (if z = 1 ∨ z = 3 then sgn T c else 0)
  - (if z = 2 ∨ z = 3 then sgn T d else 0)

lemma Window.small (W : Window D R c d a Q b) (z : ℕ) :
    smallVal b z = ∑ T ∈ D.filter (· ⊆ Q.erase a), subrow z c d T := by
  obtain ⟨f,H,h0,h1,h2,rfl⟩ := W.enc
  let L := (range 64).filter (fun t => code D R Q f t = true ∧ bt t 2 = false)
  have e : smallVal (code D R Q f) z = ∑ t ∈ L, dropTerm z t := by
    unfold smallVal L
    rw [sum_filter]
    refine sum_congr rfl fun t _ => ?_
    cases eb : code D R Q f t <;> cases et : bt t 2 <;> simp [dropTerm,et]
  rw [e]
  refine sum_bij (fun t _ => emb f t) ?_ ?_ ?_ ?_
  · intro t ht
    obtain ⟨ht',hc,hd⟩ := mem_filter.mp ht
    refine mem_filter.mpr ⟨(W.live H t).mp hc,subset_erase.mpr ⟨H.emb_sub t,?_⟩⟩
    rw [← h2,H.mem_emb (by decide : 2 < 6)]
    simp [hd]
  · intro t ht s hs e
    exact H.emb_inj (mem_range.mp (mem_filter.mp ht).1) (mem_range.mp (mem_filter.mp hs).1) e
  · intro T hT
    obtain ⟨hd,hq⟩ := mem_filter.mp hT
    obtain ⟨hq,ha⟩ := subset_erase.mp hq
    obtain ⟨t,ht,et⟩ := H.emb_surj hq
    refine ⟨t,mem_filter.mpr ⟨mem_range.mpr ht,(W.live H t).mpr (et ▸ hd),?_⟩,et⟩
    rw [← Bool.not_eq_true,← H.mem_emb (by decide : 2 < 6),et,h2]
    exact ha
  · intro t ht
    obtain ⟨ht',-,hd⟩ := mem_filter.mp ht
    simp only [subrow,sgn,dropTerm,hd,Bool.false_eq_true,if_false,card_emb H (mem_range.mp ht'),
      ← h0,← h1,H.mem_emb (by decide : 0 < 6),H.mem_emb (by decide : 1 < 6)]

lemma Window.rate (W : Window D R c d a Q b) :
    uu D R Q c = wt 1 (discount b) ∧ uu D R Q d = wt 2 (discount b) := by
  obtain ⟨f,H,h0,h1,h2,rfl⟩ := W.enc
  have K (j) (hj : j < 6) := ee_code W.frame.fam H hj (W.sub (H.mem hj))
  simp only [uu,wt,discount,W.val,← h0,← h1,K 0 (by decide),K 1 (by decide)]
  by_cases hn : total (code D R Q f) < 0
  · simp only [hn, if_true, true_and]
    split_ifs <;> norm_num at *
  · simp [hn]

lemma sum_sgn {T B : Finset α} (hb : B.card = 5) (ht : T ⊆ B) :
    ∑ k ∈ B, sgn T k = 5 - 2 * (T.card : ℤ) := by
  have e (k) : sgn T k = 1 - 2 * (if k ∈ T then (1:ℤ) else 0) := by
    unfold sgn
    split <;> norm_num
  have f : B.filter (· ∈ T) = T := by rw [filter_mem_eq_inter,inter_eq_right.mpr ht]
  simp only [e]
  rw [sum_sub_distrib,← mul_sum,← sum_filter,f,sum_const,sum_const,hb]
  norm_num

lemma sum_adjusted {B T : Finset α} (hb : B.card = 5) (ht : T ⊆ B) (hc : c ∈ B)
    (hd : d ∈ B) (hne : c ≠ d) (z : ℕ) (w : α → ℤ)
    (wc : w c = wt 1 z) (wd : w d = wt 2 z) (wo : ∀ i ∈ B, i ≠ c → i ≠ d → w i = 2) :
    ∑ k ∈ B, w k * sgn T k = subrow z c d T := by
  have e (k) (hk : k ∈ B) : w k * sgn T k =
      2 * sgn T k -
        (if k = c then (if z = 1 ∨ z = 3 then sgn T c else 0) else 0) -
        (if k = d then (if z = 2 ∨ z = 3 then sgn T d else 0) else 0) := by
    by_cases h : k = c
    · subst k
      rw [wc,if_pos rfl,if_neg hne,wt]
      split_ifs <;> ring
    by_cases k' : k = d
    · subst k
      rw [wd,if_neg h,if_pos rfl,wt]
      split_ifs <;> ring
    rw [wo k hk h k',if_neg h,if_neg k']
    ring
  rw [sum_congr rfl e,sum_sub_distrib,sum_sub_distrib,← mul_sum,sum_sgn hb ht]
  simp [subrow,hc,hd]

end OMA.OneInactive

namespace OMA.OneInactive
open Finset
variable {α : Type*} [DecidableEq α]
variable {D : Finset (Finset α)} {R Q Y : Finset α} {c d a : α} {b u : ℕ → Bool}

lemma Window.inc (W : Window D R c d a Q b) : c ∈ Q ∧ d ∈ Q ∧ a ∈ Q := by
  obtain ⟨f,H,h0,h1,h2,-⟩ := W.enc
  rw [← h0, ← h1, ← h2]
  exact ⟨H.mem (by decide),H.mem (by decide),H.mem (by decide)⟩

lemma Window.card (W : Window D R c d a Q b) : Q.card = 6 := by
  obtain ⟨f,H,-⟩ := W.enc
  rw [← H.img, card_image_of_injOn,card_range]
  exact fun i hi k hk => H.inj i (mem_range.mp hi) k (mem_range.mp hk)

lemma GG_sum (D : Finset (Finset α)) (R Q Y : Finset α) :
    GG D R (Q,Y) =
      ∑ T ∈ D.filter (· ⊆ Q), ∑ k ∈ Q.filter (· ∈ R), uu D R Y k * sgn T k := by
  have E (k : α) : ee D Q k = ∑ T ∈ D.filter (· ⊆ Q), sgn T k := by
    rw [ee,← filter_filter,← filter_filter]
    unfold sgn
    rw [sum_ite,sum_const,sum_const]
    simp only [nsmul_eq_mul]
    ring
  simp only [GG,E,mul_sum]
  exact sum_comm

/-- Adding the inactive point contributes either zero or the whole
positive row count. The other five contributions use the two discounts. -/
lemma Window.pay (W : Window D R c d a Q b) (U : Window D R c d a Y u)
    {k : α} (hk : {k} ∉ D) (hi : Q ∩ Y = core3 c d a) :
    smallVal b (discount u) ≤ GG D R (insert k (Q.erase a),Y) := by
  have hr : Q.erase a ⊆ R := (erase_subset a Q).trans W.sub
  have hb : (Q.erase a).card = 5 := by rw [card_erase_of_mem W.inc.2.2,W.card]
  have hc : c ∈ Q.erase a := mem_erase.mpr ⟨W.frame.ca,W.inc.1⟩
  have hd : d ∈ Q.erase a := mem_erase.mpr ⟨W.frame.da,W.inc.2.1⟩
  have E : D.filter (· ⊆ insert k (Q.erase a)) = D.filter (· ⊆ Q.erase a) := by
    refine filter_congr fun T hT => ⟨fun h j hj => ?_,fun h => h.trans (subset_insert _ _)⟩
    rcases mem_insert.mp (h hj) with rfl | h'
    · exact (nodead W.frame.fam hT hj hk (fun i hi hn =>
        W.hs i (mem_erase.mp ((mem_insert.mp (h hi)).resolve_left hn)).2)).elim
    · exact h'
  rw [W.small,GG_sum,E]
  refine sum_le_sum fun T hT => ?_
  have hB := (mem_filter.mp hT).2
  have hw (i) (hi' : i ∈ Q.erase a) (hn : i ≠ c) (hn' : i ≠ d) : uu D R Y i = 2 := by
    apply uu_out
    intro hy
    obtain ⟨ha,hq⟩ := mem_erase.mp hi'
    have h : i ∈ core3 c d a := hi ▸ mem_inter.mpr ⟨hq,hy⟩
    simp [core3,ha,hn,hn'] at h
  rw [← sum_adjusted hb hB hc hd W.frame.cd _ _ U.rate.1 U.rate.2 hw]
  refine sum_le_sum_of_subset_of_nonneg ?_ ?_
  · exact fun i hi' => mem_filter.mpr ⟨mem_insert_of_mem hi',hr hi'⟩
  · intro j _ hj
    have h : j ∉ T := fun ht => hj (hB ht)
    rw [sgn,if_neg h,mul_one]
    exact le_trans (by decide : (0 : ℤ) ≤ 1) (uu_bd D R Y j).1

lemma Window.back (W : Window D R c d a Q b) (U : Window D R c d a Y u)
    {k : α} (hk : {k} ∉ D) :
    GG D R (Q,insert k (Y.erase a)) = 2 * total b := by
  have hkn : k ∉ Y := fun h => hk (U.hs _ h)
  have hcard : (insert k (Y.erase a)).card = 6 := by
    rw [card_insert_of_notMem (fun h => hkn (mem_erase.mp h).2),card_erase_of_mem U.inc.2.2,U.card]
  rw [← W.val]
  exact GG_two (not_lt.mpr (deadpos W.frame.fam hcard (mem_insert_self _ _) hk))

end OMA.OneInactive

namespace OMA.OneInactive
open Finset
variable {α : Type*} [DecidableEq α]

structure Arena (D : Finset (Finset α)) (R : Finset α) (c d a k : α) (U : Finset α)
    (ι : α → α) : Prop where
  frame : Frame D R c d a
  dead : {k} ∉ D
  live : ∀ i ∈ U, i ≠ k → {i} ∈ D
  hk : k ∈ U \ {c,d}
  ia : ι k = a
  ka : k ≠ a
  inv : ∀ i ∈ U \ {c,d}, ι i ∈ U \ {c,d} ∧ ι (ι i) = i

def space [Fintype α] (c d : α) (U : Finset α) (ι : α → α) :=
  (((univ : Finset α).powersetCard 6) ×ˢ ((univ : Finset α).powersetCard 6)).filter
    (fun q : Finset α × Finset α => q.1 ∩ q.2 = {c,d} ∧ q.1 ∪ q.2 = U ∧
      ∀ i ∈ U \ {c,d}, (i ∈ q.1 ↔ ι i ∉ q.1))

def active [Fintype α] (c d k : α) (U : Finset α) (ι : α → α) :=
  (space c d U ι).filter (fun q => k ∉ q.1)

def varying (c d a k : α) (U : Finset α) := U \ insert k (core3 c d a)
def opposite (k a : α) (q : Finset α × Finset α) := (tf k a q).swap

lemma opposite_twice (k a : α) (q) : opposite k a (opposite k a q) = q := by
  simp [opposite,tf,fl_fl]

variable [Fintype α]
variable {D : Finset (Finset α)} {R U : Finset α} {c d a k : α} {ι : α → α}
variable {q : Finset α × Finset α}

lemma in_space : q ∈ space c d U ι ↔ Hf {c,d} U ι q := by
  simp [space,Hf,mem_powersetCard,and_assoc]

lemma in_active : q ∈ active c d k U ι ↔ Hf {c,d} U ι q ∧ k ∉ q.1 := by
  simp only [active,mem_filter,in_space]

lemma Arena.aa (G : Arena D R c d a k U ι) (h : q ∈ active c d k U ι) : a ∈ q.1 ∧ a ∉ q.2 := by
  obtain ⟨H,hk⟩ := in_active.mp h
  have E := H.2.2.2.2 _ G.hk
  rw [G.ia] at E
  have A : a ∈ q.1 := not_not.mp (mt E.mpr hk)
  have he := (G.inv _ G.hk).1
  rw [G.ia] at he
  rw [H.not2 he]
  exact ⟨A,not_not.mpr A⟩

lemma Arena.opp (G : Arena D R c d a k U ι) (h : q ∈ active c d k U ι) :
    opposite k a q ∈ active c d k U ι := by
  obtain ⟨H,-⟩ := in_active.mp h
  have H' := H.flip G.inv G.hk
  rw [G.ia] at H'
  exact in_active.mpr ⟨H'.swap G.inv, fun hk => (G.aa h).2 (mem_fl_left.mp hk)⟩

lemma Arena.incl (G : Arena D R c d a k U ι) (h : q ∈ active c d k U ι) : core3 c d a ⊆ q.1 := by
  have H := (in_active.mp h).1
  have e : ({c,d} : Finset α) ⊆ q.1 := H.2.2.1 ▸ inter_subset_left
  simp only [core3,insert_subset_iff,singleton_subset_iff]
  exact ⟨e (by simp),e (by simp),(G.aa h).1⟩

lemma Arena.scheme (G : Arena D R c d a k U ι) (h : q ∈ active c d k U ι) :
    ∃ b, Window D R c d a q.1 b := by
  obtain ⟨H,hk⟩ := in_active.mp h
  have E : q.1 ⊆ U := H.2.2.2.1 ▸ subset_union_left
  exact G.frame.window H.1 (G.incl h) (fun i hi => G.live i (E hi) (fun e => hk (e ▸ hi)))

lemma Arena.move (G : Arena D R c d a k U ι) (h : q ∈ active c d k U ι) :
    q.2 = insert k ((opposite k a q).1.erase a) := by
  have H := G.opp h
  have he : fl k a (opposite k a q).1 = q.2 := fl_fl _ _ _
  rw [← he]
  exact fl_eq (G.aa H).1 (in_active.mp H).2

lemma Arena.meet (G : Arena D R c d a k U ι) (h : q ∈ active c d k U ι) :
    q.1 ∩ (opposite k a q).1 = core3 c d a := by
  have H := (in_active.mp h).1
  refine Subset.antisymm ?_ (subset_inter (G.incl h) (G.incl (G.opp h)))
  intro i hi
  obtain ⟨hi,hj⟩ := mem_inter.mp hi
  by_cases ha : i = a
  · simp [core3,ha]
  have hi' : i ∈ q.2 := (mem_fl_ne (fun (e : i = k) => (in_active.mp h).2 (e ▸ hi)) ha).mp hj
  have : i ∈ ({c,d} : Finset α) := H.2.2.1 ▸ mem_inter.mpr ⟨hi,hi'⟩
  simp only [mem_insert,mem_singleton] at this
  rcases this with h|h <;> simp [core3,h]

lemma Arena.diff (_G : Arena D R c d a k U ι) (h : q ∈ active c d k U ι) :
    ∀ i ∈ q.1, i ∈ varying c d a k U ↔ i ∉ core3 c d a := by
  obtain ⟨H,hk⟩ := in_active.mp h
  have E : q.1 ⊆ U := H.2.2.2.1 ▸ subset_union_left
  intro i hi
  have ne : i ≠ k := fun e => hk (e ▸ hi)
  simp [varying,ne,E hi]

lemma Arena.three (G : Arena D R c d a k U ι) (h : q ∈ active c d k U ι) :
    (q.1 ∩ varying c d a k U).card = 3 := by
  have E : q.1 ∩ varying c d a k U = q.1 \ core3 c d a := by
    ext i
    rw [mem_inter,mem_sdiff]
    exact and_congr_right (G.diff h i)
  rw [E,card_sdiff_of_subset (G.incl h),(in_active.mp h).1.1,G.frame.card]

omit [Fintype α] in
lemma varying_mem {i : α} (hi : i ∈ varying c d a k U) :
    i ∈ U \ ({c,d} : Finset α) ∧ i ≠ k ∧ i ≠ a := by
  simp only [varying,core3,mem_sdiff,mem_insert,mem_singleton] at hi ⊢
  tauto

lemma Arena.other (_G : Arena D R c d a k U ι) (h : q ∈ active c d k U ι) {i : α}
    (hi : i ∈ varying c d a k U) : i ∈ (opposite k a q).1 ↔ i ∉ q.1 := by
  obtain ⟨hi,hk,ha⟩ := varying_mem hi
  exact (mem_fl_ne hk ha).trans ((in_active.mp h).1.not2 hi)

lemma Arena.flip (G : Arena D R c d a k U ι) (h : q ∈ active c d k U ι) {i : α}
    (hi : i ∈ varying c d a k U) : tf i (ι i) q ∈ active c d k U ι := by
  obtain ⟨hi,hk,ha⟩ := varying_mem hi
  obtain ⟨H,hq⟩ := in_active.mp h
  have e : k ≠ ι i := fun e => ha ((G.inv i hi).2.symm.trans ((congrArg ι e.symm).trans G.ia))
  exact in_active.mpr ⟨H.flip G.inv hi, fun ht => hq ((mem_fl_ne hk.symm e).mp ht)⟩

lemma flip_not {i : α} (h : q ∈ active c d k U ι) (hi : i ∈ varying c d a k U) :
    i ∈ (tf i (ι i) q).1 ↔ i ∉ q.1 := by
  have H := (in_active.mp h).1.2.2.2.2 i (varying_mem hi).1
  exact mem_fl_left.trans (by tauto)

end OMA.OneInactive

namespace OMA.OneInactive
open Finset
variable {α : Type*} [DecidableEq α]

lemma permute_sum {β : Type*} {A : Finset β} (τ : β → β) (h : ∀ q ∈ A, τ q ∈ A)
    (ht : ∀ q, τ (τ q) = q) (f : β → ℤ) :
    ∑ q ∈ A, f (τ q) = ∑ q ∈ A, f q :=
  sum_nbij' τ τ h h (fun q _ => ht q) (fun q _ => ht q) (fun _ _ => rfl)

def delta (C Q : Finset α) : ℤ := 2 * (Q ∩ C).card - (C.card : ℤ)

lemma delta_sum (C Q : Finset α) :
    ∑ i ∈ C, (if i ∈ Q then (1:ℤ) else -1) = delta C Q := by
  have E (i) : (if i ∈ Q then (1:ℤ) else -1) = 2 * (if i ∈ Q then (1:ℤ) else 0) - 1 := by
    split <;> norm_num
  simp only [E]
  rw [sum_sub_distrib,← mul_sum, ← sum_filter, filter_mem_eq_inter, inter_comm C Q,
    sum_const, sum_const,delta]
  simp

lemma move_one (C Q : Finset α) (i j : α) : delta C Q ≤ delta C (fl i j Q) + 2 := by
  have inc : Q ∩ C ⊆ insert i (insert j (fl i j Q ∩ C)) := by
    intro x hx
    by_cases h : x = i
    · simp [h]
    by_cases h' : x = j
    · simp [h']
    exact mem_insert_of_mem (mem_insert_of_mem (mem_inter.mpr
      ⟨(mem_fl_ne h h').mpr (mem_inter.mp hx).1, (mem_inter.mp hx).2⟩))
  by_cases H : i ∈ Q
  · by_cases H' : j ∈ Q
    · have h : fl i j Q = Q := by
        ext t
        by_cases ht : t = i
        · rw [ht,mem_fl_left]; exact iff_of_true H' H
        by_cases ht' : t = j
        · rw [ht',mem_fl_right]; exact iff_of_true H H'
        exact mem_fl_ne ht ht'
      rw [h]; omega
    · have E : Q ∩ C ⊆ insert i (fl i j Q ∩ C) := by
        intro t ht
        rcases mem_insert.mp (inc ht) with he|h
        · exact mem_insert.mpr (Or.inl he)
        rcases mem_insert.mp h with he|h
        · exact (H' (he ▸ (mem_inter.mp ht).1)).elim
        exact mem_insert_of_mem h
      have := (card_le_card E).trans (card_insert_le _ _)
      unfold delta
      omega
  · have E : Q ∩ C ⊆ insert j (fl i j Q ∩ C) := by
      intro t ht
      exact (mem_insert.mp (inc ht)).resolve_left (fun he => H (he ▸ (mem_inter.mp ht).1))
    have := (card_le_card E).trans (card_insert_le _ _)
    unfold delta
    omega

variable [Fintype α]
variable {D : Finset (Finset α)} {R U C : Finset α} {c d a k : α} {ι : α → α}
variable {q : Finset α × Finset α}

lemma Arena.swing (G : Arena D R c d a k U ι) (hC : C ⊆ varying c d a k U) :
    ∑ q ∈ active c d k U ι, (delta C q.1)^2 ≤ ∑ _q ∈ active c d k U ι, (C.card : ℤ) := by
  let A := active c d k U ι
  let W (i : α) (q : Finset α × Finset α) :=
    (if i ∈ q.1 then (1:ℤ) else -1) * delta C q.1
  have B (i) (hi : i ∈ C) : ∑ q ∈ A, W i q ≤ ∑ _q ∈ A, (1:ℤ) := by
    let τ := tf i (ι i)
    have E : ∑ q ∈ A, W i (τ q) = ∑ q ∈ A, W i q :=
      permute_sum τ (fun _ hq => G.flip hq (hC hi)) (tf_tf i (ι i)) _
    have H : ∑ q ∈ A, (W i q + W i (τ q)) ≤ ∑ _q ∈ A, ((1:ℤ)+1) := by
      refine sum_le_sum fun q hq => ?_
      have e : i ∈ (τ q).1 ↔ i ∉ q.1 := flip_not hq (hC hi)
      have e₁ : delta C q.1 ≤ delta C (τ q).1 + 2 := move_one _ _ _ _
      have e₂ := move_one C (τ q).1 i (ι i)
      change delta C (τ q).1 ≤ delta C (τ (τ q)).1 + 2 at e₂
      rw [show τ (τ q) = q from tf_tf _ _ _] at e₂
      unfold W
      by_cases h : i ∈ q.1
      · rw [if_pos h, if_neg (mt e.mp (not_not.mpr h)),one_mul,neg_one_mul]
        omega
      · rw [if_neg h, if_pos (e.mpr h),one_mul,neg_one_mul]
        omega
    rw [sum_add_distrib,E,sum_add_distrib] at H
    omega
  have H := sum_le_sum B
  rw [sum_comm, sum_comm (s := C)] at H
  refine le_trans ?_ (H.trans ?_)
  · refine sum_le_sum fun q _ => le_of_eq ?_
    unfold W
    rw [← sum_mul,delta_sum,pow_two]
  · simp [A]

end OMA.OneInactive

namespace OMA.OneInactive
open Finset
variable {α : Type*} [DecidableEq α] [Fintype α]
variable {D : Finset (Finset α)} {R U C : Finset α} {c d a k : α} {ι : α → α}
variable {q : Finset α × Finset α}

lemma Arena.partition (G : Arena D R c d a k U ι) (h : q ∈ active c d k U ι)
    (hC : C ⊆ varying c d a k U) :
    (q.1 ∩ C).card + ((opposite k a q).1 ∩ C).card = C.card := by
  have E : (opposite k a q).1 ∩ C = C \ (q.1 ∩ C) := by
    ext i
    rw [mem_inter,mem_sdiff,mem_inter]
    by_cases hi : i ∈ C
    · simp [G.other h (hC hi),hi]
    · simp [hi]
  rw [E,add_comm,card_sdiff_add_card_eq_card inter_subset_right]

lemma Arena.six (G : Arena D R c d a k U ι) (h : q ∈ active c d k U ι) :
    (varying c d a k U).card = 6 := by
  have := G.partition h (show varying c d a k U ⊆ varying c d a k U from Subset.rfl)
  rw [G.three h,G.three (G.opp h)] at this
  exact this.symm

lemma Arena.balance (G : Arena D R c d a k U ι) (hC : C ⊆ varying c d a k U) :
    ∑ q ∈ active c d k U ι, rebate (q.1 ∩ C).card ((opposite k a q).1 ∩ C).card ≤ 0 := by
  let V := varying c d a k U
  let A := active c d k U ι
  let L := if C.card ≤ 3 then C else V \ C
  have hL : L ⊆ varying c d a k U := by
    unfold L
    split
    · exact hC
    · exact sdiff_subset
  have E (q) (hq : q ∈ A) :
      rebate (q.1 ∩ C).card ((opposite k a q).1 ∩ C).card = (delta L q.1)^2 - L.card := by
    have hm := G.partition hq hC
    have ht := G.three hq
    have hs := G.six hq
    unfold rebate delta L
    by_cases hc : C.card ≤ 3
    · rw [if_pos hc,min_eq_left (by omega)]
      congr 2 <;> omega
    · have e : q.1 ∩ (V \ C) = (q.1 ∩ V) \ (q.1 ∩ C) := by
        ext i
        simp only [mem_sdiff,mem_inter]
        tauto
      rw [if_neg hc,e,card_sdiff_of_subset (inter_subset_inter Subset.rfl hC),card_sdiff_of_subset hC,
          min_eq_right (by omega)]
      have hc6 := card_le_card hC
      have hh := card_le_card (inter_subset_inter (Subset.refl q.1) hC)
      rw [show ((q.1 ∩ C).card : ℤ) - ((opposite k a q).1 ∩ C).card =
            -(2 * (((q.1 ∩ varying c d a k U).card - (q.1 ∩ C).card : ℕ) : ℤ) -
              (((varying c d a k U).card - C.card : ℕ) : ℤ)) by omega, neg_sq]
      congr 1 <;> omega
  rw [sum_congr rfl E, sum_sub_distrib]
  exact sub_nonpos.mpr (G.swing hL)

end OMA.OneInactive

namespace OMA.OneInactive
open Finset
variable {α : Type*} [DecidableEq α]
variable {D : Finset (Finset α)} {R Q U : Finset α} {c d a k : α} {ι : α → α}
variable {q : Finset α × Finset α}

lemma Window.thirty {b} (W : Window D R c d a Q b) (h : ∀ T ∈ D, T ⊆ Q → T.card ≤ 3) :
    30 ≤ total b := by
  let L : Finset (Finset α) := Q.image fun i => {i}
  have eL : ∀ S ∈ L, S.card = 1 := by
    intro S hS
    obtain ⟨i,-,rfl⟩ := mem_image.mp hS
    exact card_singleton _
  have E : (∅ : Finset α) ∉ L := by
    intro hm
    have := eL _ hm
    simp at this
  have K : L.card = 6 := by
    rw [show L = Q.image (fun i => ({i} : Finset α)) from rfl, card_image_of_injOn,W.card]
    intro i hi j hj he
    simpa using he
  have sub : insert ∅ L ⊆ D.filter (· ⊆ Q) := by
    intro T ht
    rcases mem_insert.mp ht with rfl|ht
    · exact mem_filter.mpr ⟨W.frame.fam.zero,empty_subset _⟩
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    exact mem_filter.mpr ⟨W.hs _ hi,singleton_subset_iff.mpr hi⟩
  have eq : xs D R Q = ∑ T ∈ D.filter (· ⊆ Q), (6 - 2 * (T.card : ℤ)) := by
    rw [xs_sum,inter_eq_left.mpr W.sub,W.card]
    refine sum_congr rfl fun T ht => ?_
    rw [inter_eq_left.mpr ((mem_filter.mp ht).2.trans W.sub)]
    norm_num
  rw [← W.val, eq]
  have low : (30:ℤ) = ∑ T ∈ insert ∅ L, (6 - 2 * (T.card : ℤ)) := by
    have E₁ : ∑ T ∈ L, (6 - 2 * (T.card : ℤ)) = ∑ _T ∈ L, (4:ℤ) :=
      sum_congr rfl fun T ht => by rw [eL _ ht]; norm_num
    rw [sum_insert E,E₁,sum_const,K]
    norm_num
  rw [low]
  refine sum_le_sum_of_subset_of_nonneg sub fun T ht _ => ?_
  have hi := h T (mem_filter.mp ht).1 (mem_filter.mp ht).2
  omega

def bonus (b : ℕ → Bool) : ℤ := if 30 ≤ total b then 16 else 0

variable [Fintype α]

lemma Arena.rescue (G : Arena D R c d a k U ι) (h : q ∈ active c d k U ι)
    {B : Finset α × Finset α → ℕ → Bool}
    (H : ∀ p ∈ active c d k U ι, Window D R c d a p.1 (B p))
    (h0 : layout D c d a = 0) :
    (3 : ℤ) * bonus (B q) ≤ harvest (B q) (B (opposite k a q)) +
      ∑ i ∈ q.1 ∩ varying c d a k U, bonus (B (tf i (ι i) q)) := by
  obtain ⟨hhi,hlo⟩ := free_row (u := B (opposite k a q)) (H q h).ready ((H q h).form.1.trans h0)
  have nn (i) : 0 ≤ bonus (B (tf i (ι i) q)) := by unfold bonus; split <;> omega
  have hn := sum_nonneg (s := q.1 ∩ varying c d a k U) fun i _ => nn i
  by_cases hh : 30 ≤ total (B q)
  · rw [bonus,if_pos hh]
    have := hhi hh
    omega
  rw [bonus,if_neg hh]
  rcases hlo with ht | ⟨ht,hx,he⟩
  · omega
  obtain ⟨i,hi,hb⟩ := (H q h).large he hx
  obtain ⟨hiq,hic⟩ := mem_sdiff.mp hi
  have hiv := (G.diff h i hiq).mpr hic
  have H' := H _ (G.flip h hiv)
  have hip := (flip_not h hiv).not.mpr (not_not.mpr hiq)
  have lux : 30 ≤ total (B (tf i (ι i) q)) := by
    apply H'.thirty
    intro T ht hT
    have hiT : i ∉ T := fun h' => hip (hT h')
    have inc : T ⊆ insert (ι i) (q.1 ∩ T) := by
      intro j hj
      by_cases hj' : j = ι i
      · exact mem_insert.mpr (Or.inl hj')
      have hji : j ≠ i := fun e => hiT (e ▸ hj)
      exact mem_insert_of_mem (mem_inter.mpr ⟨(mem_fl_ne hji hj').mp (hT hj),hj⟩)
    have hcard := (card_le_card inc).trans (card_insert_le _ _)
    have := hb T ht hiT
    omega
  have one := single_le_sum (f := fun j => bonus (B (tf j (ι j) q))) (fun j _ => nn j)
    (mem_inter.mpr ⟨hiq,hiv⟩)
  rw [bonus,if_pos lux] at one
  omega

lemma Arena.payout (G : Arena D R c d a k U ι) (f : Finset α × Finset α → ℤ) :
    (∑ q ∈ active c d k U ι, ∑ i ∈ q.1 ∩ varying c d a k U, f (tf i (ι i) q)) =
    ∑ q ∈ active c d k U ι, 3 * f q := by
  let A := active c d k U ι
  let V := varying c d a k U
  have E (i) (hi : i ∈ V) :
      ∑ q ∈ A, (if i ∈ q.1 then f (tf i (ι i) q) else 0) =
      ∑ q ∈ A, (if i ∉ q.1 then f q else 0) := by
    rw [← permute_sum (A := A) (tf i (ι i)) (fun _ hq => G.flip hq hi) (tf_tf i (ι i))
      (fun q => if i ∈ q.1 then f (tf i (ι i) q) else 0)]
    refine sum_congr rfl fun q hq => ?_
    simp only [flip_not hq hi, tf_tf]
  have M := sum_congr (rfl : V = V) E
  rw [sum_comm, sum_comm (s := V)] at M
  refine Eq.trans ?_ (M.trans ?_)
  · refine sum_congr rfl fun q _ => ?_
    rw [← sum_filter,filter_mem_eq_inter,inter_comm]
  · refine sum_congr rfl fun q hq => ?_
    have e : V.filter (fun i => i ∉ q.1) = (opposite k a q).1 ∩ V := by
      rw [inter_comm,← filter_mem_eq_inter]
      exact filter_congr fun i hi => (G.other hq hi).symm
    rw [← sum_filter,e,sum_const,G.three (G.opp hq),nsmul_eq_mul]
    norm_num

end OMA.OneInactive

namespace OMA.OneInactive
open Finset
variable {α : Type*} [DecidableEq α] [Fintype α]
variable {D : Finset (Finset α)} {R U : Finset α} {c d a k : α} {ι : α → α}
variable {q : Finset α × Finset α}
variable {B : Finset α × Finset α → ℕ → Bool}

lemma Arena.scores (G : Arena D R c d a k U ι)
    (H : ∀ p ∈ active c d k U ι, Window D R c d a p.1 (B p)) :
    0 ≤ ∑ q ∈ active c d k U ι, retained (B q) (discount (B (opposite k a q))) := by
  let A := active c d k U ι
  have E (f : Finset α × Finset α → ℤ) :
      ∑ q ∈ A, f (opposite k a q) = ∑ q ∈ A, f q :=
    permute_sum _ (fun _ hq => G.opp hq) (opposite_twice _ _) _
  by_cases hk : layout D c d a = 0
  · have s := sum_le_sum (s := A) (fun q hq => G.rescue hq H hk)
    rw [sum_add_distrib, G.payout (fun q => bonus (B q))] at s
    have e : 0 ≤ ∑ q ∈ A, harvest (B q) (B (opposite k a q)) := by unfold A at s ⊢; omega
    unfold harvest at e
    rw [sum_sub_distrib,sum_add_distrib,E (fun q => bank (B q))] at e
    simpa only [add_sub_cancel_right] using e
  let V := varying c d a k U
  let P := colour D c d V
  let M := colour D d c V
  let f (q : Finset α × Finset α) := retained (B q) (discount (B (opposite k a q)))
  let r (L : Finset α) (q : Finset α × Finset α) :=
    rebate (q.1 ∩ L).card ((opposite k a q).1 ∩ L).card
  have hb (q) (hq : q ∈ A) :
      0 ≤ f q + f (opposite k a q) + 2 * (r P q + r M q) := by
    have W := H _ hq
    have Y := H _ (G.opp hq)
    have C := W.count (G.diff hq)
    have C' := Y.count (G.diff (G.opp hq))
    have h₀ := priced_pair W.ready Y.ready (ne_of_eq_of_ne W.form.1 hk)
      (Y.form.1.trans W.form.1.symm)
    rw [C.1,C.2,C'.1,C'.2] at h₀
    unfold f
    rw [opposite_twice]
    exact h₀
  have hp : ∑ q ∈ A, r P q ≤ 0 := G.balance (C := P) (filter_subset _ _)
  have hm : ∑ q ∈ A, r M q ≤ 0 := G.balance (C := M) (filter_subset _ _)
  have s := sum_nonneg hb
  rw [sum_add_distrib,sum_add_distrib,E f,← mul_sum,sum_add_distrib] at s
  change 0 ≤ ∑ q ∈ A, f q
  omega

lemma Arena.result (G : Arena D R c d a k U ι) :
    0 ≤ ∑ q ∈ space c d U ι, vv (GG D R q) := by
  let A := active c d k U ι
  let F (q : Finset α × Finset α) := vv (GG D R q)
  have ex (p) (hp : p ∈ A) : ∃ b, Window D R c d a p.1 b := G.scheme hp
  choose! B H using ex
  have E : ∑ q ∈ A, F (opposite k a q).swap = ∑ q ∈ A, F q.swap :=
    permute_sum (opposite k a) (fun _ h => G.opp h) (opposite_twice _ _) (fun q => F q.swap)
  have K : ∑ q ∈ space c d U ι, F q = ∑ q ∈ A, (F q + F q.swap) := by
    refine pair_sum _ (fun q => k ∉ q.1) Prod.swap F ?_ ?_ ?_
    · exact fun _ h => in_space.mpr ((in_space.mp h).swap G.inv)
    · exact fun _ _ => rfl
    · exact fun q h => not_iff_not.mpr ((in_space.mp h).not2 G.hk)
  change 0 ≤ ∑ q ∈ space c d U ι, F q
  rw [K,sum_add_distrib,← E,← sum_add_distrib]
  refine (G.scores H).trans (sum_le_sum fun q hq => ?_)
  have W := H _ hq
  have Y := H _ (G.opp hq)
  have h₁ : GG D R q = 2 * total (B q) := by
    change GG D R (q.1,q.2) = _
    rw [G.move hq]
    exact W.back Y G.dead
  have h₂ : smallVal (B q) (discount (B (opposite k a q))) ≤ GG D R (opposite k a q).swap := by
    change _ ≤ GG D R (fl k a q.1,(opposite k a q).1)
    rw [fl_eq (G.aa hq).1 (in_active.mp hq).2]
    exact W.pay Y G.dead (G.meet hq)
  unfold retained F
  rw [h₁]
  exact add_le_add le_rfl (mono_vv h₂)
end OMA.OneInactive

open Finset OMA.OneInactive

set_option maxHeartbeats 1000000 in
/-- The matching-cube inequality with one inactive label. No negativity
assumption on the initial pair is needed. -/
theorem OMA.solution : OMA.R_mo_514705_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro n D R e u g ι h0 hD _ hat hrep huni he hu hg N M _ _ hI hl _ _ _ _ hNs _ hι
  obtain ⟨k,hk,hd,huq⟩ := hl
  have F : Fam D R := ⟨h0,hD,hat,hrep,huni⟩
  obtain rfl : e = ee D := funext fun Q => funext (he Q)
  obtain rfl : u = uu D R := funext fun Q => funext (hu Q)
  have hkN : k ∉ N := fun h => hd (hNs k h)
  have hK : k ∈ (N ∪ M) \ (N ∩ M) :=
    mem_sdiff.mpr ⟨mem_union_right _ hk, fun h => hkN (mem_inter.mp h).1⟩
  have A : ι k ∈ N := not_not.mp (mt (hι k hK).2.2.mpr hkN)
  have ha : ι k ∉ N ∩ M := (mem_sdiff.mp (hι k hK).1).2
  have pair : ∃ c d : Fin n, c ≠ d ∧ N ∩ M = {c,d} ∧
      (({d,ι k} : Finset (Fin n)) ∈ D → ({c,ι k} : Finset (Fin n)) ∈ D) := by
    obtain ⟨x,y,hxy,e⟩ := card_eq_two.mp hI
    by_cases h : ({x,ι k} : Finset (Fin n)) ∈ D
    · exact ⟨x,y,hxy,e,fun _ => h⟩
    · exact ⟨y,x,hxy.symm,e.trans (pair_comm _ _),fun f => (h f).elim⟩
  obtain ⟨c,d,hcd,E,ho⟩ := pair
  have hca : c ≠ ι k := fun e => ha (by rw [E,← e]; simp)
  have hda : d ≠ ι k := fun e => ha (by rw [E,← e]; simp)
  have G : Arena D R c d (ι k) k (N ∪ M) ι := by
    refine ⟨⟨F,hcd,hca,hda,ho⟩,hd,?_,E ▸ hK,rfl,fun e => hkN (e ▸ A),?_⟩
    · intro i hi hin
      rcases mem_union.mp hi with h|h
      · exact hNs i h
      · exact Classical.byContradiction fun h' => hin (huq i h h')
    · intro i hi
      rw [← E] at hi ⊢
      exact ⟨(hι i hi).1,(hι i hi).2.1⟩
  have hgg (q : Finset (Fin n) × Finset (Fin n)) :
      max (min (g q.1 q.2) 12) (g q.1 q.2 - 12) = vv (GG D R q) := by
    rw [hg q.1 q.2]
    rfl
  simp only [E,hgg]
  refine G.result.trans (le_of_eq (sum_congr ?_ (fun _ _ => rfl)))
  ext q
  simp only [space,mem_filter]
