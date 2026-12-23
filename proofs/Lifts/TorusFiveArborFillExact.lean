import TorusFiveArborFillColors
namespace Torus.Projection.Energy.Fill
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι κ:Type} {f:ι→Point} {V:Finset ι}
variable {t c x y:ℤ} {P Q:Point} {W:Finset Point}


open Box Box.Cycle Box.Cycle.Pattern

theorem Works.layers (hm:0<m) (A:Works m k d) (D:m.primeFactors.card≤2):
    AlwaysSheets m k d:=by
  intro α f V H
  obtain ⟨κ,g,U,_,_,T⟩:=A.finish hm H
  obtain ⟨z,Z,E⟩:=colors (of_few hm D _ _ _ _ T.test)
  have L (i) (I:i∈V): Sum.inl i∈V.disjSum U:=inl_mem_disjSum.mpr I
  exact ⟨fun i=>z (.inl i),fun _ I=>Z _ (L _ I),
    fun _ I _ J B=>E _ (L _ I) _ (L _ J)
      ⟨Sum.inl_injective.ne B.1,B.2⟩⟩

theorem AlwaysSheets.few (hm:0<m) (A:AlwaysSheets m 2 d) : m.primeFactors.card≤2:=by
  by_contra! R
  have L:m≤2^(m.log2+1):=Nat.le_of_lt ((Nat.log2_lt hm.ne').mp (Nat.lt_succ_self _))
  obtain ⟨ι,I,f,E,T,_,G⟩:=counterexample R L
  have K:Abundant m 2 d f univ:=⟨Near.fromCap hm T,by rw [card_univ,E,mul_comm m];omega⟩
  obtain ⟨S,_,U,W⟩:=(A _ _ _ K).pair hm
  apply G
  refine ⟨S,?_⟩
  intro t c
  have B:Local m (fun y=>t*y+c):=fun _ _ _ _ X=>(X.mul_left _).add_right _
  have P:=U _ B
  have Q:=W _ B
  have C:=two_test hm T E t c
  rw [pick,card_filter] at P Q C ⊢
  have J:=sum_sdiff (subset_univ S)
    (f:=fun i=>if (f i).1≡t*(f i).2+c [ZMOD m] then 1 else (0:ℕ))
  omega

theorem all_sheets (hm:0<m) :
    (∀k,AlwaysSheets m k d) ↔ m.primeFactors.card≤2 ∧ Many m d := by
  constructor
  · intro K
    exact ⟨(K 2).few hm,(safe_many hm).mp fun k=>(K k).safe hm⟩
  rintro ⟨F,D⟩ k
  exact (D.works hm k).layers hm F

theorem two_sheets (hm:0<m) :
    AlwaysSheets m 2 d ↔ m.primeFactors.card≤2 ∧ Two m d :=by
  exact ⟨fun K=>⟨K.few hm,(safe_two hm).mp (K.safe hm)⟩,fun K=>(K.2.works hm).layers hm K.1⟩

end Torus.Projection.Energy.Fill
