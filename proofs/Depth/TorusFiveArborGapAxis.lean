import TorusFiveArborGapFrame
namespace Torus.ArcGap
open Finset TangentProof
variable {p:ℕ} [Fact p.Prime] {S:Finset (XY p)} {O u v w:XY p}
local notation "K" => ZMod p
noncomputable section

variable {W X:XY p→ZMod p}

theorem Frame.swap (F:Frame O W X):Frame O X W:=by
  refine ⟨F.vanish.symm,?_⟩
  intro f h
  obtain ⟨a,b,G⟩:=F.expand _ h
  exact ⟨b,a,fun u=>by rw [G];ring⟩

theorem Frame.factor (F:Frame O W X):
    ∃c:K,∀u v w,det u v w=c*((W v-W u)*(X w-X u)-(X v-X u)*(W w-W u)):=by
  obtain ⟨a,b,G⟩:=F.expand Prod.fst ⟨1,0,0,by simp⟩
  obtain ⟨d,e,H⟩:=F.expand Prod.snd ⟨0,1,0,by simp⟩
  refine ⟨a*e-b*d,fun u v w=>?_⟩
  unfold det
  rw [G u,G v,G w,H u,H v,H w]
  ring

theorem Frame.inject (F:Frame O W X) (H:Arc S) (A:O∈S)
    (N:∀z∈S.erase O,W z≠0) (U:u∈S.erase O) (V:v∈S.erase O)
    (E:X u/W u=X v/W v):u=v:=by
  by_contra G
  obtain ⟨c,C⟩:=F.factor
  apply H O A u (mem_erase.mp U).2 v (mem_erase.mp V).2
    (mem_erase.mp U).1.symm (mem_erase.mp V).1.symm G
  rw [C,F.vanish.1,F.vanish.2]
  have J:=(div_eq_div_iff (N u U) (N v V)).mp E
  linear_combination -c*J

def axis (S:Finset (XY p)) (O:XY p) (W X:XY p→K) (i:↥(S.erase O)):K:=X i.val/W i.val
def depth (S:Finset (XY p)) (O:XY p) (W:XY p→K) (i:↥(S.erase O)):K:=(W i.val)⁻¹

theorem Frame.graph (F:Frame O W X) (H:Arc S) (A:O∈S) (size:S.card=p)
    (N:∀z∈S.erase O,W z≠0) (M:∀z∈S.erase O,X z≠0):
    Graph (axis S O W X) (depth S O W):=by
  have E:Function.Injective (axis S O W X):=fun i j e=>
    Subtype.ext (F.inject H A N i.property j.property e)
  have Z (i:↥(S.erase O)):axis S O W X i≠0:=div_ne_zero (M _ i.property) (N _ i.property)
  refine ⟨Z,?_,?_⟩
  · have R:univ.image (axis S O W X)=univ.erase 0:=by
      apply eq_of_subset_of_card_le
      · intro t h
        obtain ⟨i,_,rfl⟩:=mem_image.mp h
        exact mem_erase.mpr ⟨Z i,mem_univ _⟩
      rw [card_image_of_injective _ E,card_univ,Fintype.card_coe,card_erase_of_mem A,size,
        card_erase_of_mem (mem_univ _),card_univ,ZMod.card]
    intro t ht
    obtain ⟨i,_,L⟩:=mem_image.mp (R.symm ▸ (mem_erase.mpr ⟨ht,mem_univ _⟩):
      t∈univ.image (axis S O W X))
    exact ⟨i,L⟩
  intro i j k ij ik jk L
  have eq {m n:↥(S.erase O)} (h:axis S O W X m≠axis S O W X n):m.val≠n.val:=
    fun e=>h (congrArg _ (Subtype.ext e))
  have mem (m:↥(S.erase O)):m.val∈S:=(mem_erase.mp m.property).2
  obtain ⟨c,C⟩:=F.factor
  apply H _ (mem i) _ (mem j) _ (mem k) (eq ij) (eq ik) (eq jk)
  rw [C]
  have ni:=N i.val i.property
  have nj:=N j.val j.property
  have nk:=N k.val k.property
  unfold axis depth at L
  field_simp at L
  apply mul_left_cancel₀ ni
  linear_combination c*L

end
end Torus.ArcGap
