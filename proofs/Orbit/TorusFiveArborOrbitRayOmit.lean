import TorusFiveArborOrbitRayBest
namespace Torus.Near.Trit
open Finset Tall
open scoped Classical
variable {b t p N k : ℕ} {I : Type} {U V:Finset I} {w:I→Fin t} {f:I→Point}
local notation "F" => ZMod 3
variable {x y z:Fin t} {i j l:I} {c:F}


theorem Form.omit_one (H:Form b k (2*k)) (A:3*k=10*3^b) (S:k≤t):
    Form b t (t+k-1):=by
  obtain ⟨f,w,B⟩:=H
  let U:=univ.erase (⟨0,by have:=Nat.pow_pos Nat.prime_three.pos (n:=b);omega⟩:Fin (2*k))
  let l:Fin (2*k):=⟨0,by have:=Nat.pow_pos Nat.prime_three.pos (n:=b);omega⟩
  let G:↥U ⊕ Fin (t-k)→Point:=Sum.elim (fun i=>f i.val) (fun _=>f l)
  let W:↥U ⊕ Fin (t-k)→Fin k ⊕ Fin (t-k):=Sum.map (fun i=>w i.val) id
  have Y (i:↥U):i.val≠l:=(mem_erase.mp i.property).1
  apply form G W
  · rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_coe,
      card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    omega
  · simp [Nat.add_sub_of_le S]
  · rintro (i|i) (j|j) E Q <;>simp [W] at E
    · exact congrArg Sum.inl (Subtype.ext (B.sep i.val (mem_univ _) j.val (mem_univ _) E Q))
    exact congrArg Sum.inr E
  rintro (i|i) (j|j) v ij iv jv E L <;>simp [W] at E
  · have K:i.val≠j.val:=fun R=>ij (congrArg Sum.inl (Subtype.ext R))
    cases v with
    | inl v=>
      exact B.safe i.val (mem_univ _) j.val (mem_univ _) v.val (mem_univ _) K
        (fun R=>iv (congrArg Sum.inl (Subtype.ext R)))
        (fun R=>jv (congrArg Sum.inl (Subtype.ext R))) E L
    | inr v=>
      exact B.safe i.val (mem_univ _) j.val (mem_univ _) l (mem_univ _) K (Y _) (Y _) E L
  exact ij (congrArg Sum.inr E)

end Torus.Near.Trit
