import TorusOverlap

/-! Segre's tangent identity for a complete graph over an odd prime field. -/
namespace Torus.Parabola
open TangentProof Finset
variable {p : ℕ} [Fact p.Prime] (f : ZMod p → ZMod p)
local notation "F" => ZMod p

def pt (x : F) : XY p := (x,f x)
def graph := univ.image (pt f)

theorem mem (x : F) : pt f x ∈ graph f := mem_image_of_mem _ (mem_univ _)

omit [Fact p.Prime] in
theorem inj : Function.Injective (pt f) := fun _ _ e => congrArg Prod.fst e

theorem card : (graph f).card=p := by
  rw [graph,card_image_of_injective _ (inj f),card_univ,ZMod.card]

theorem outside (x : F) : none ∈ missing (graph f) (pt f x) := by
  refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
  rintro h
  obtain ⟨u,hu,diru⟩ := mem_image.mp h
  obtain ⟨ne,mem'⟩ := mem_erase.mp hu
  obtain ⟨y,_,rfl⟩ := mem_image.mp mem'
  have n : y≠x := fun h => ne (by rw [h])
  simp [dir,pt,sub_ne_zero.mpr n] at diru

theorem miss (ha : Arc (graph f)) (x : F) :
    ∃ t : F, missing (graph f) (pt f x) = {none,some t} := by
  have two := missing_card (d:=2) ha (mem f x) (by rw [card])
  have one := card_erase_of_mem (outside f x)
  rw [two] at one
  obtain ⟨d,h⟩ := card_eq_one.mp one
  have ne : d≠none := by
    intro e
    exact (notMem_erase none _) (h.symm ▸ (mem_singleton.mpr e.symm))
  cases d with
  | none => exact (ne rfl).elim
  | some t =>
    refine ⟨t,?_⟩
    rw [←h,insert_erase (outside f x)]

theorem normal (x : F) : TangentProof.norm (graph f) (pt f x) = -1 := by
  let T := (graph f).erase (pt f x)
  have nx {z} (hz : z∈T) : z.1-x≠0 := by
    obtain ⟨ne,mem'⟩ := mem_erase.mp hz
    obtain ⟨y,_,rfl⟩ := mem_image.mp mem'
    exact sub_ne_zero.mpr fun e => ne (congrArg (pt f) e)
  have eq : TangentProof.norm (graph f) (pt f x)=∏ u : Fˣ, (u : F) := by
    refine prod_bij (fun z hz => Units.mk0 _ (nx hz)) (fun _ _ => mem_univ _) ?_ ?_ ?_
    · intro u hu v hv e
      have l : u.1-x=v.1-x := congrArg Units.val e
      obtain ⟨r,_,rfl⟩ := mem_image.mp (mem_erase.mp hu).2
      obtain ⟨s,_,rfl⟩ := mem_image.mp (mem_erase.mp hv).2
      exact congrArg (pt f) (sub_left_injective (show r-x=s-x from l))
    · intro u _
      have ne : pt f ((u:F)+x)≠pt f x := (inj f).ne (by simp [u.ne_zero])
      exact ⟨_,mem_erase.mpr ⟨ne,mem f _⟩,Units.ext (show (u:F)+x-x=u by ring)⟩
    intro z hz
    exact ite_eq_right (nx hz)
  rw [eq,← Units.coe_prod (fun u : Fˣ => u),FiniteField.prod_univ_units_id_eq_neg_one]
  simp

#print axioms normal
end Torus.Parabola
