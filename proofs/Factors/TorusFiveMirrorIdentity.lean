import TorusFiveMirrorWeight
namespace Torus.Mirror
open Finset Torus.Tree Torus.RowGraph
variable {p : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {f : ZMod p → ZMod p} {x y : ZMod p}

def holes (f : F→F) (x : F) := univ \ (rest x).image (slope f x)
def prodGap (f : F→F) (x s : F) := ∏ t∈holes f x, (s-t)
def coeff (f : F→F) (x : F) := ∑ t∈holes f x, t
def term (f : F→F) (x : F) := ∏ t∈holes f x, t

theorem Clean.key (h : Clean f) (hx : x≠0) (hy : y∈rest x) :
    prodGap f x (slope f x y)*wtPair f x y = -1 := by
  let L := rest x
  let T := L.image (slope f x)
  let t := slope f x y
  have tT : t∈T := mem_image_of_mem _ hy
  have eq : holes f x = (univ.erase t) \ (T.erase t) := by
    rw [holes]
    change univ \ T = _
    ext u
    by_cases v : u=t
    · simp [v,tT]
    simp [v]
  have e : (∏ z ∈ L.erase y, (t-slope f x z)) = ∏ a ∈ T.erase t, (t-a) := by
    refine prod_bij (fun z _ => slope f x z) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro z hz
      obtain ⟨ne,m⟩ := mem_erase.mp hz
      exact mem_erase.mpr ⟨fun g => ne (h x hx m hy g),mem_image_of_mem _ m⟩
    · intro u hu v hv g
      exact h x hx (mem_erase.mp hu).2 (mem_erase.mp hv).2 g
    intro u hu
    obtain ⟨ne,m⟩ := mem_erase.mp hu
    obtain ⟨z,hz,rfl⟩ := mem_image.mp m
    exact ⟨z,mem_erase.mpr ⟨mt (congrArg (slope f x)) ne,hz⟩,rfl⟩
  rw [prodGap,wtPair,omitTwo,eq,e,prod_sdiff (erase_subset_erase _ (subset_univ _)),field_product]

theorem Clean.identity (h : Clean f) (hx : x≠0) (hy : y≠0) (ne : x≠y) :
    x*prodGap f x (slope f x y)+y*prodGap f y (slope f x y)=0 := by
  have a := h.key hx (y:=y) (by simp [rest,hy,ne.symm])
  have b := h.key hy (y:=x) (by simp [rest,hx,ne])
  rw [symmetry f x y] at b
  have nz : wtPair f x y≠0 := by
    intro e
    rw [e,mul_zero] at a
    exact zero_ne_one (neg_eq_zero.mp a.symm).symm
  apply mul_right_cancel₀ nz
  have e := flip f hx hy ne
  linear_combination x*a - x*b + prodGap f y (slope f x y)*e

theorem Clean.count (h : Clean f) (hx : x≠0) : (holes f x).card=2 := by
  have a := card_erase_add_one (mem_univ (0:F))
  have b := card_erase_add_one (show x∈univ.erase 0 by simp [hx])
  unfold holes
  rw [card_sdiff_of_subset (subset_univ _),card_image_iff.mpr (h x hx),rest]
  omega

theorem Clean.eval (h : Clean f) (hx : x≠0) (s : F) :
    prodGap f x s=s^2-coeff f x*s+term f x := by
  obtain ⟨a,b,ab,g⟩ := card_eq_two.mp (h.count hx)
  simp [prodGap,coeff,term,g,ab]
  ring

#print axioms Clean.identity
end Torus.Mirror
