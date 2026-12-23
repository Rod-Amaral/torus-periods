import TorusFiveArborBoxOpposite
namespace Torus.Projection
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι:Type} {f:ι→Point} {V:Finset ι}

namespace Box
open Function Rigid
variable {S:Finset ℕ} {e:ℕ→ℕ} {i j:ι}

theorem Apart.both (hr:0<r) (A:Apart r f i j) (I:i∈V) (J:j∈V):
    ∃u,Local r u ∧ i∈pick r u f V ∧ j∈pick r u f V:=by
  obtain ⟨w,W⟩:=inv_mod ((apart_iff hr).mp A)
  let t:=((f j).1-(f i).1)*w
  refine ⟨fun y=>t*(y-(f i).2)+(f i).1,
    fun _ _ _ _ h=>((h.sub_right _).mul_left t).add_right _,
    mem_filter.mpr ⟨I,by simp⟩,mem_filter.mpr ⟨J,?_⟩⟩
  convert ((W.symm.mul_left ((f j).1-(f i).1)).add_right (f i).1) using 1
  · ring
  unfold t;ring

theorem Pairing.varies (hr:1<r) (A:Pairing r f V) (I:i∈V) (J:j∈V)
    (L:ι→ℕ) (D:L i≠L j):
    ∃x∈V,∃y∈V,L x≠L y ∧ Apart r f x y:=by
  by_cases K:Apart r f i j
  · exact ⟨i,I,j,J,D,K⟩
  have E:=(A.sides hr I).2 _ (constant r 0)
  rw [card_eq_one] at E
  obtain ⟨z,Z⟩:=E
  have C:=mem_filter.mp (mem_filter.mp (Z.symm ▸ mem_singleton_self z:
    z∈pick r (fun _=>0) f (V.filter (fun y=>Apart r f i y)))).1
  by_cases F:L i=L z
  · exact ⟨j,J,z,C.1,by rw [←F];exact Ne.symm D,
      ((A.opposite hr I C.1 J C.2).mp K).symm⟩
  exact ⟨i,I,z,C.1,F,C.2⟩

def Family (r p a:ℕ) (f:ι→Point) (V:Finset ι):Prop:=
  ∀u,Local (p^a) u → Pairing r f (pick (p^a) u f V)

theorem mixing (hp:p.Prime) {u v:ℤ→ℤ} (U:Local (p^a) u) (B:Local (p^a) v)
    (t:ℕ):
    ∃w,Local (p^a) w ∧ ∀x:ι,x∈pick (p^a) w f V ↔
      if label f p x=t then x∈pick (p^a) u f V else x∈pick (p^a) v f V:=by
  obtain ⟨d,D⟩:=splice (e:=fun _=>a) hp ⟨v,B⟩ ⟨u,U⟩ t
  refine ⟨d.val,d.2,?_⟩
  intro x
  simp only [pick,mem_filter,label,D]
  split <;> rfl

#print axioms Pairing.varies

end Box

end Torus.Projection
