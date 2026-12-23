import TorusFiveChainGridTune
import TorusFiveChainGridLabels
namespace Torus.Chain
open Torus.Sixteen Torus.Weave Finset

open scoped Classical
noncomputable section

def pickSlope (e:ℕ) (k:Fin 4) : ℕ := if e=0 then 24+4*k.val else 16+2*k.val
def weakRay (e q:ℕ) (k:Fin 4) : Prop :=
  (tile (straight (pickSlope e k))).testBit (gap (ix 1 e) q)=true

set_option maxHeartbeats 6000000 in
theorem weakCheck : ∀x:Fin 16,∀y:Fin 64,x.val%2=0→
    (y.val%16=0 → ∃k:Fin 4, (tile (straight (pickSlope 0 k))).testBit (gap (ix 1 0) (ix x y))=true) ∧
    (y.val%8=2*x.val%8 → ∃k:Fin 4, (tile (straight (pickSlope 2 k))).testBit (gap (ix 1 2) (ix x y))=true):=by
  decide +kernel

variable (B:Board) {i j k:I23} {t:ℤ}

theorem Board.on_ray (n:ℕ) (l:n<40) (ij:i≠j) (jk:j≠k)
    (p:(tile (straight n)).testBit (gap (B.key j) (B.key i))=true)
    (q:(tile (straight n)).testBit (gap (B.key j) (B.key k))=true) : i=k:=by
  by_contra e
  have E:straight n=stripe n:=straight_eq ⟨n,l⟩
  rw [E] at p q
  obtain ⟨u,hx,hy⟩:=stripe_diff p
  obtain ⟨v,jx,jy⟩:=stripe_diff q
  exact B.ok j i k ij.symm jk e ⟨u,v,sx n,sy n,hx,hy,jx,jy⟩

theorem Board.pivot (p:B.At j 1 t) (q:t=0∨t=2)
    (big:5≤(B.part 0 0).card) :
    ∃i∈B.part 0 0, (B.y i-t*B.x i)%(if t=0 then 16 else 8)≠0:=by
  by_contra! h
  have place : ∀i∈B.part 0 0,∃k:Fin 4,weakRay t.toNat (B.key i) k:=by
    intro i hi
    have d:=h i hi
    have e:=(B.part_mem _ _ _).mp hi
    obtain ⟨x,y,hx,hy,g,fx,fy⟩:=coords (B.pt i)
    change B.x i%16=x at fx
    change B.y i%64=y at fy
    have A:=weakCheck ⟨x,hx⟩ ⟨y,hy⟩ (by dsimp only;omega)
    unfold key
    rw [g]
    rcases q with rfl|rfl
    · norm_num at d
      exact A.1 (by dsimp only;omega)
    norm_num at d
    exact A.2 (by dsimp only;omega)
  choose! f hf using place
  have ne (i:I23) (e:i∈B.part 0 0) : i≠j:=by
    rintro rfl
    have u:=(B.part_mem _ _ _).mp e
    have b:=p.1;unfold Int.ModEq at b
    omega
  have C:(B.part 0 0).card≤(univ:Finset (Fin 4)).card:=by
    refine card_le_card_of_injOn f (fun _ _=>mem_univ _) ?_
    intro i hi k hk e
    have x:=hf i hi
    rw [e] at x
    have D:B.key j=ix 1 t.toNat:=by
      rw [p.key]
      rcases q with rfl|rfl <;> rfl
    refine B.on_ray (pickSlope t.toNat (f k)) (by unfold pickSlope;split <;> omega)
      (ne _ hi) (ne _ hk).symm ?_ ?_
    · rw [D];exact x
    rw [D];exact hf k hk
  simp at C
  omega

#print axioms Board.pivot
end

end Torus.Chain
