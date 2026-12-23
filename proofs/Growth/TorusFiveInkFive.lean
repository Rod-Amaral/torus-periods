import TorusFiveInkOpposed
namespace Torus.Duplex.Ridge.Glass
open Digits Ovals Finset Mirror.Spin Mirror.Spin.Ink
local instance : Fact (Nat.Prime 13) := ⟨by decide⟩
variable {a b t:ℕ} {F:Board 13 a b t} {P Q:Row t}

def key (i:Fin 5):ℕ:=![0,4,6,7,9] i

theorem hits : ∀ i j:Fin 5,i≠j→(key i:ZMod 13)≠key j ∧
    ∃ v:Fin 13,Left 13 12 0 (key i) (key j) v := by
  unfold Left
  decide +kernel

theorem distinct (xy:P.2≠Q.2) (p:F.Solid P) (r:F.Solid Q) (eq:F.e P=F.e Q) :
    5≤(F.pal P).card := by
  have R := clear xy p r eq
  have S := clear xy.symm r p eq.symm
  have E:∃ w:Fin 5→ZMod 13,Function.Injective (fun i=>F.S (pos P (w i))) := by
    rcases opposed (arc p) (arc r) R S with e|V0
    · refine ⟨fun i=>key i,?_⟩
      intro i j h
      by_contra n
      exact R.free _ _ (↑(key i):ZMod 13) (hits i j n).1 (by rw [e];simp [det]) (Fair.twin h)
    obtain ⟨V⟩:=V0
    refine ⟨fun i=>V.atX (key i),?_⟩
    intro i j h
    by_contra n
    obtain ⟨k,v,W⟩:=hits i j n
    exact R.free _ _ _ (V.inj.ne k) (V.leftLine W) (Fair.twin h)
  obtain ⟨w,J⟩:=E
  have L:univ.image (fun i=>F.S (pos P (w i)))⊆F.pal P:=by
    intro s h
    obtain ⟨i,_,rfl⟩:=mem_image.mp h
    exact mem_image.mpr ⟨_,mem_univ _,rfl⟩
  have K:=card_le_card L
  rwa [card_image_of_injective _ J,card_univ,Fintype.card_fin] at K

theorem rate (F:Board 13 a b t) : F.rate 4 := by
  intro i k x y xy h c e
  have l:=distinct (P:=(i,x)) (Q:=(k,y)) xy h c e
  have r:=distinct (P:=(k,y)) (Q:=(i,x)) xy.symm c h e.symm
  omega

theorem bound (ht:3≤t) (h:Labels 26 (2^a*13^(b+1)) t) :
    t+4*meetFloor 13 b t≤2^a := by
  obtain ⟨F⟩:=from_labels (q:=13) (by decide) ht h
  exact F.pressure (by decide) (rate F)

#print axioms bound
end Torus.Duplex.Ridge.Glass
