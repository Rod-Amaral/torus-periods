import TorusFiveArborOrbitRayTwistWest
namespace Torus.Duplex.Twist
open Digits Ovals Mix Finset
open scoped Classical
variable {a b d c r m n t p:ℕ}

variable {u v w:F} {x y z:B} {e h:Fin c} {l:Fin r} {i j k:Node c r}

variable {s t₁:Site c r} {o:Out c r} {d₀ d₁:Tail}


theorem supplement {α β γ:Type} [Fintype α] [Fintype β] [Fintype γ]
    (H:Fintype.card α+Fintype.card β≤Fintype.card γ)
    (f:β ↪ γ):∃g:(α ⊕ β) ↪ γ,∀i:β,g (.inr i)=f i:=by
  let S:Finset γ:=univ.image f
  have K:S.card=Fintype.card β:=by unfold S;rw [card_image_of_injective _ f.injective,card_univ]
  obtain ⟨h⟩:Nonempty (α ↪ ↥(Sᶜ)):=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_coe,card_compl,K];omega)
  have miss (i:α) (j:β):(h i).val≠f j:=by
    intro E
    apply (mem_compl.mp (h i).property)
    exact mem_image.mpr ⟨j,mem_univ _,E.symm⟩
  let p:α ⊕ β→γ:=Sum.elim (fun i=>(h i).val) f
  have J:Function.Injective p:=by
    intro i j E
    cases i with
    | inl i=>
      cases j with
      | inl j=>exact congrArg Sum.inl (h.injective (Subtype.ext E))
      | inr j=>exact (miss i j E).elim
    | inr i=>
      cases j with
      | inl j=>exact (miss j i E.symm).elim
      | inr j=>exact congrArg Sum.inr (f.injective E)
  exact ⟨⟨p,J⟩,fun _=>rfl⟩

def shade_split:Tone c r→(Fin r×F) ⊕ Tone c 0
  | .solid n u=>.inl (n,u)
  | .focus e x=>.inr (.focus e x)
  | .rest e d=>.inr (.rest e d)
  | .calm e d=>.inr (.calm e d)

theorem shade_inj:Function.Injective (shade_split (c:=c) (r:=r)):=by
  intro i j H
  cases i <;> cases j <;> simp [shade_split] at H ⊢ <;> exact H

structure West (c r a:ℕ) where
  use:Tone c r ↪ Fin (2^(a+2))
  colour:∀t:Tone c r,∀x:B,shade t=some x → (use t).val%2=x.val
  link:∀e:Fin c,∀x y:B,(use (.focus e x)).val≡(use (.focus e y)).val [MOD 2^(a+1)]

theorem west_room (H:17*r+32*c≤2^(a+2)) (J:32*c≤2^(a+1)):Nonempty (West c r a):=by
  let f:Tone c 0 ↪ Fin (2^(a+2)):=
    ⟨fun i=>⟨paint a i,paint_lt J i⟩,fun _ _ h=>paint_inj J (congrArg Fin.val h)⟩
  obtain ⟨g,G⟩:=supplement (α:=Fin r×F) (by simp [F,tones,mul_comm];omega) f
  refine ⟨⟨(⟨shade_split,shade_inj⟩:Tone c r ↪ _).trans g,?_,?_⟩⟩
  · intro t x E
    change (g (shade_split t)).val%2=x.val
    cases t with
    | solid=>contradiction
    | calm e d=>simp [shade] at E;subst x;rw [shade_split,G];simp [f,paint,Nat.add_mod]
    | rest e d=>simp [shade] at E;subst x;rw [shade_split,G];simp [f,paint]
    | focus e y=>simp [shade] at E;subst x;rw [shade_split,G];exact paint_even a e y
  intro e x y
  change (g (.inr (.focus e x))).val≡(g (.inr (.focus e y))).val [MOD 2^(a+1)]
  rw [G,G]
  simp [f,paint,Nat.ModEq,Nat.add_mul_mod_self_left]

end Torus.Duplex.Twist
