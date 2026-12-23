import TorusFiveArborOrbitRayMistScale
namespace Torus.Duplex.Ridge.Current
open Finset
open scoped Classical
noncomputable section
variable {q k d n:ℕ} [Fact q.Prime]
local notation "K" => ZMod q
variable {S T:Finset (ZMod q)} {u v w a b c:ZMod q} {f g h:ZMod q→ZMod q}


def gap (T:Finset K) (f:K→K):Finset K:=univ.filter (fun x=>f x∈T ↔ x∈T)
def diff (T:Finset K) (a:K):Finset K:=univ.filter (fun x=>¬(x+a∈T ↔ x∈T))
def close (T:Finset K) (f:K→K):Prop:=Function.Injective f ∧ 25*(gap T f).card≤q

theorem bad : u∈gap T f↔(f u∈T ↔ u∈T):=by simp [gap]
theorem changes : u∈diff T a↔¬(u+a∈T ↔ u∈T):=by simp [diff]

theorem compose_bound (A:close T f) (B:close T g) (C:close T h):
    25*(gap T (fun x=>h (g (f x)))).card≤3*q:=by
  let V:=univ.filter (fun x=>f x∈gap T g)
  let W:=univ.filter (fun x=>g (f x)∈gap T h)
  have J:V.card≤(gap T g).card:=
    card_le_card_of_injOn f (fun _ I=>(mem_filter.mp I).2) A.1.injOn
  have L:W.card≤(gap T h).card:=
    card_le_card_of_injOn (g ∘ f) (fun _ I=>(mem_filter.mp I).2) (B.1.comp A.1).injOn
  have E:gap T (fun x=>h (g (f x)))⊆gap T f ∪ (V∪W):=by
    intro x I
    have H:h (g (f x))∈T↔x∈T:=bad.mp I
    by_cases D:f x∈T↔x∈T
    · exact mem_union_left _ (bad.mpr D)
    by_cases F₀:g (f x)∈T↔f x∈T
    · exact mem_union_right _ (mem_union_left _
        (mem_filter.mpr ⟨mem_univ _,bad.mpr F₀⟩))
    exact mem_union_right _ (mem_union_right _
      (mem_filter.mpr ⟨mem_univ _,bad.mpr (by tauto)⟩))
  have H:=(card_le_card E).trans (card_union_le _ _)
  have H₀:=card_union_le V W
  have :=A.2
  have :=B.2
  have :=C.2
  omega

theorem shifts (A:close T f) (B:close T g) (C:close T h)
    (E:∀x,h (g (f x))=h (f (g x))+a):
    25*(diff T a).card≤6*q:=by
  let P:=fun x=>h (g (f x))
  let Q:=fun x=>h (f (g x))
  have L:Function.Surjective Q:=Finite.surjective_of_injective (C.1.comp (A.1.comp B.1))
  have U:diff T a⊆(gap T P ∪ gap T Q).image Q:=by
    intro x I
    obtain ⟨v,rfl⟩:=L x
    have H:=changes.mp I
    rw [←show P v=Q v+a from E v] at H
    exact mem_image.mpr ⟨v,mem_union.mpr (by rw [bad,bad];tauto),rfl⟩
  have J:=(card_le_card U).trans (card_image_le.trans (card_union_le _ _))
  have H:25*(gap T P).card≤3*q:=compose_bound A B C
  have D:25*(gap T Q).card≤3*q:=compose_bound B A C
  omega

end
end Torus.Duplex.Ridge.Current
