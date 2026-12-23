import TorusFiveChordSecant
namespace Torus.Mirror
open Finset
open scoped Classical
noncomputable section
variable {p a b k t n m d u e : ℕ}
local notation "F" => ZMod p
variable {S T V W : Finset (ZMod p)} {x y z : ZMod p} {f g h : ZMod p→ZMod p}

def miss (S:Finset F) (f:F→F) := S.filter (fun x=>f x∉S)
def loss (S:Finset F) (f:F→F) := (miss S f).card

theorem mem_miss : x∈miss S f ↔ x∈S ∧ f x∉S := mem_filter

theorem triangle (S:Finset F) (inj:Function.Injective g) (eq:∀x,f (g x)=h x) :
    loss S h ≤ loss S g+loss S f := by
  let A:=miss S h \ miss S g
  have v:A.card≤(miss S f).card:=by
    apply card_le_card_of_injOn g _ inj.injOn
    intro x hx
    obtain ⟨j,l⟩:=mem_sdiff.mp hx
    obtain ⟨r,w⟩:=mem_miss.mp j
    exact mem_miss.mpr ⟨of_not_not fun a=>l (mem_miss.mpr ⟨r,a⟩),by rwa [eq]⟩
  have w:=card_le_card (show miss S h⊆miss S g∪A by
    intro x hx
    by_cases q:x∈miss S g
    · exact mem_union_left _ q
    exact mem_union_right _ (mem_sdiff.mpr ⟨hx,q⟩))
  exact (w.trans (card_union_le _ _)).trans (Nat.add_le_add_left v _)

theorem compare (S:Finset F) (inj:Function.Injective g) (eq:∀x,f (g x)=h x) :
    loss S f≤loss S g+loss S h := by
  let A:=S.filter (fun x=>g x∈S ∧ h x∈S)
  have w:A.card≤(S \ miss S f).card:=by
    apply card_le_card_of_injOn g _ inj.injOn
    intro x j
    obtain ⟨_,u,v⟩:=mem_filter.mp j
    exact mem_sdiff.mpr ⟨u,fun l=>(mem_miss.mp l).2 ((eq x).symm ▸ v)⟩
  have v:S⊆A∪(miss S g ∪ miss S h):=by
    intro x hx
    simp only [mem_union,A,mem_filter,mem_miss,hx,true_and]
    tauto
  rw [card_sdiff_of_subset (show miss S f⊆S from filter_subset _ _)] at w
  have j:=(card_le_card v).trans (card_union_le _ _)
  have l:=card_union_le (miss S g) (miss S h)
  have q:=(card_le_card (show miss S f⊆S from filter_subset _ _))
  unfold loss;omega

#print axioms compare
end
end Torus.Mirror
