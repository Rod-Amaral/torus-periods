import TorusFiveArborAntiReview
namespace Torus.Mirror.Spin.Mixing
open Finset
open scoped Classical
noncomputable section
variable {p a b k t n m d u e : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {S T V W : Finset (ZMod p)} {x y z v w α β : ZMod p} {D:Curve p}

variable {f g:ZMod p→ZMod p} {q j:ℕ} {U R:ZMod p→Point}

open Torus.TwoRows
variable {c s l:ℕ}

namespace Branch
variable {h a₁ b₁ u₁ t₁:ℕ}

def Common (m:ℕ) (U:F→Point) (S:Finset F):Prop:=
  ∀x∈S,∀y∈S,(U x).1≡(U y).1 [ZMOD m]

def Thins (p m n t d:ℕ) [Fact p.Prime]:Prop:=
  ∀(U R:ZMod p→Point) (S:Finset (ZMod p)),S.Nonempty → Common m U S →
    ∃A⊆S,A.Nonempty ∧ S.card≤t*A.card ∧ ∃D:Finset (ZMod p),D.card≤d ∧
      ∀x∈A,∀y∈A,∀v∉D,Line m n (U x) (U y) (R v)

def group (R:F→Point) (m:ℕ) (u:ZMod m):Finset F:=
  univ.filter (fun v=>TwoRows.row m (R v)=u)

def heavy (R:F→Point) (m d:ℕ) [NeZero m]:Finset (ZMod m):=
  univ.filter fun u=>d<(group R m u).card

theorem count (R:F→Point) (m d:ℕ) [NeZero m]:
    (heavy R m d).card*(d+1)≤p:=by
  rw [←smul_eq_mul,←sum_const]
  calc
    _ ≤ ∑u∈heavy R m d,(group R m u).card:=sum_le_sum fun u I=>(mem_filter.mp I).2
    _ ≤ p:=by
      unfold group
      rw [sum_card_fiberwise_eq_card_filter]
      exact upper _

theorem select (q b:ℕ) (R:F→Point) (D:d<p):
    ∃w:F→ℕ,∀x,w x≤b ∧ d<(group R (q^w x) (TwoRows.row (q^w x) (U x))).card ∧
      (w x<b → (group R (q^(w x+1)) (TwoRows.row (q^(w x+1)) (U x))).card≤d):=by
  let P:=fun (x:F) (j:ℕ)=>d<(group R (q^j) (TwoRows.row (q^j) (U x))).card
  refine ⟨fun x=>Nat.findGreatest (P x) b,fun x=>?_⟩
  have E:P x 0:=by
    have H:group R 1 (TwoRows.row 1 (U x))=univ:=filter_true_of_mem fun _ _=>Subsingleton.elim _ _
    unfold P
    rw [pow_zero,H,card_univ,ZMod.card]
    exact D
  refine ⟨Nat.findGreatest_le (P:=P x) _,Nat.findGreatest_spec (P:=P x) (Nat.zero_le b) E,?_⟩
  intro L
  by_contra! R₁
  exact Nat.not_succ_le_self _ (Nat.le_findGreatest (P:=P x) L R₁)

#print axioms select

end Branch

end
end Torus.Mirror.Spin.Mixing
