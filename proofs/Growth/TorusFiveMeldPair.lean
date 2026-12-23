import TorusFiveDuoPrefix
import TorusFiveBinaryShared
namespace Torus.Mirror.Spin.Meld
open Finset
open scoped Classical
noncomputable section
variable {p a b k t n m d u e : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {S T V W : Finset (ZMod p)} {x y z : ZMod p} {f g h : ZMod p→ZMod p}

open Torus.Chord Polynomial
variable {D:Curve p}
local notation "P" => Polynomial (ZMod p)

variable {A B:ZMod p→Fin 2} {i j:Fin 2}

open Parabola

def patch (f g:F→F) (A:F→Fin 2) (i:Fin 2) :=
  (classOf f g A i).image (pt f)

theorem inside : patch f g A i ⊆ graph f := by
  intro t ht
  obtain ⟨x,_,rfl⟩:=mem_image.mp ht
  exact Parabola.mem _ _

theorem away {t:XY p} (ht:t∈patch f g A i) : t∉graph g := by
  obtain ⟨x,hx,rfl⟩:=mem_image.mp ht
  rintro h
  obtain ⟨y,_,e⟩:=mem_image.mp h
  have a:y=x:=congrArg Prod.fst e
  subst y
  exact mem_regular.mp (mem_filter.mp hx).1 (congrArg Prod.snd e.symm)

theorem patch_card (f g:F→F) (A:F→Fin 2) (i:Fin 2) :
    (patch f g A i).card=(classOf f g A i).card:=
  card_image_of_injective _ (Parabola.inj _)

theorem pair_card (f g:F→F) (A B:F→Fin 2) (i j:Fin 2) :
    (patch f g A i ∪ patch g f B j).card=(classOf f g A i).card+(classOf g f B j).card:=by
  rw [card_union_of_disjoint,patch_card,patch_card]
  exact disjoint_left.mpr fun _ ht hu=>away ht (inside hu)

theorem cross (l:ClosedColors f g A B) (n:i≠j) {u v w:XY p}
    (hu:u∈patch f g A i) (hv:v∈patch f g A i) (hw:w∈patch g f B j) (ne:u≠v) :
    det u v w≠0:=by
  obtain ⟨x,hx,rfl⟩:=mem_image.mp hu
  obtain ⟨y,hy,rfl⟩:=mem_image.mp hv
  obtain ⟨z,hz,rfl⟩:=mem_image.mp hw
  obtain ⟨a,b⟩:=mem_filter.mp hx
  obtain ⟨c,d⟩:=mem_filter.mp hy
  obtain ⟨e,k⟩:=mem_filter.mp hz
  rw [symm_regular] at e
  intro eq
  have v:=l x a y c (fun h=>ne (congrArg (pt f) h)) (b.trans d.symm) z e eq
  exact n (b.symm.trans (v.symm.trans k))

theorem pair_arc (hf:Arc (graph f)) (hg:Arc (graph g))
    (l:ClosedColors f g A B) (r:ClosedColors g f B A) (n:i≠j) :
    Arc (patch f g A i ∪ patch g f B j):=by
  intro u hu v hv w hw uv uw vw d
  rcases mem_union.mp hu with a|a <;> rcases mem_union.mp hv with b|b <;>
    rcases mem_union.mp hw with c|c
  · exact hf u (inside a) v (inside b) w (inside c) uv uw vw d
  · exact cross l n a b c uv d
  · apply cross l n a c b uw
    unfold det at *
    linear_combination -d
  · apply cross r n.symm b c a vw
    unfold det at *
    linear_combination d
  · apply cross l n b c a vw
    unfold det at *
    linear_combination d
  · apply cross r n.symm a c b uw
    unfold det at *
    linear_combination -d
  · exact cross r n.symm a b c uv d
  exact hg u (inside a) v (inside b) w (inside c) uv uw vw d

end
end Torus.Mirror.Spin.Meld
