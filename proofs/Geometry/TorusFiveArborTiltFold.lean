import TorusFiveArborTiltStable
namespace Torus.Projection
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι:Type} {f:ι→Point} {V:Finset ι}

namespace Rigid
variable {α:Type} {h:Finset ι→α} {u v:ℤ→ℤ}

theorem choose_part (S:Finset ι) (D:¬Flat m u) (f:ι→Point):
    ∃Q:ℤ→Prop, (∃x,Q x) ∧ (∃y,¬Q y) ∧
      (∀s t,u s ≡ u t [ZMOD m] → (Q s ↔ Q t)) ∧
      S.card≤2*(S.filter fun i=>Q (f i).2).card:=by
  unfold Flat at D
  push Not at D
  obtain ⟨x,y,D⟩:=D
  let Q (z:ℤ):Prop:=u z ≡ u y [ZMOD m]
  have K (s t:ℤ) (e:u s ≡ u t [ZMOD m]):Q s ↔ Q t:=
    ⟨fun h=>e.symm.trans h,fun h=>e.trans h⟩
  have P:Q y:=.refl _
  have N:¬Q x:=D
  by_cases L:S.card≤2*(S.filter fun i=>Q (f i).2).card
  · exact ⟨Q,⟨y,P⟩,⟨x,N⟩,K,by convert L using 1; congr 3⟩
  refine ⟨fun s=>¬Q s,⟨x,N⟩,⟨y,not_not.mpr P⟩,fun s t e=>not_congr (K s t e),?_⟩
  have E:=card_filter_add_card_filter_not (s:=S) (fun i=>Q (f i).2)
  have T:S.card≤2*(S.filter fun i=>¬Q (f i).2).card:=by omega
  convert T using 1; congr 3

theorem Stable.power (hp:p.Prime) (B:Stable (p^a) f V h) (U:Local (p^a) u)
    (N:(pick (p^a) u f V).Nonempty):
    ∃x:ℤ,(pick (p^a) (fun _=>x) f V).Nonempty ∧
      h (pick (p^a) u f V)=h (pick (p^a) (fun _=>x) f V):=by
  let _:NeZero (p^a):=⟨(Nat.pow_pos hp.pos).ne'⟩
  suffices ∀k:ℕ,∀v:ℤ→ℤ,Local (p^a) v → (pick (p^a) v f V).Nonempty →
      (outputs (p^a) v).card=k → ∃x:ℤ,(pick (p^a) (fun _=>x) f V).Nonempty ∧
      h (pick (p^a) v f V)=h (pick (p^a) (fun _=>x) f V) from this _ u U N rfl
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih=>
    intro v L W E
    by_cases D:Flat (p^a) v
    · have R:pick (p^a) v f V=pick (p^a) (fun _=>v 0) f V:=by
        ext i
        rw [pick,mem_filter,pick,mem_filter]
        exact and_congr_right fun _=>⟨fun a=>a.trans (D _ _),fun a=>a.trans (D _ _)⟩
      exact ⟨v 0,R ▸ W,congrArg h R⟩
    obtain ⟨d,lt,F,T⟩:=first_change D
    obtain ⟨Q,⟨x,X⟩,⟨y,Y⟩,K,A⟩:=choose_part (pick (p^a) v f V) T f
    let w (z:ℤ):=if Q z then v z else v x
    have H:=combine hp L Q F K x
    have J:(outputs (p^a) w).card<k:=by
      rw [←E]
      exact smaller Q x y X Y (fun s t e=>K s t (e.of_dvd
        (Int.natCast_dvd_natCast.mpr (pow_dvd_pow _ lt))))
    have I:(pick (p^a) v f V).card≤2*(pick (p^a) v f V∩pick (p^a) w f V).card:=by
      apply A.trans
      apply Nat.mul_le_mul_left
      apply card_le_card
      intro i hi
      obtain ⟨b,q⟩:=mem_filter.mp hi
      exact mem_inter.mpr ⟨b,mem_filter.mpr ⟨(mem_filter.mp b).1,by
        rw [show w (f i).2=v (f i).2 from ite_eq_left q];exact (mem_filter.mp b).2⟩⟩
    have G:=B v w L H W I
    have R:(pick (p^a) w f V).Nonempty:=by
      have:=card_pos.mpr W
      have:=card_le_card (inter_subset_right (s₁:=pick (p^a) v f V) (s₂:=pick (p^a) w f V))
      exact card_pos.mp (by omega)
    obtain ⟨c,P,Z⟩:=ih _ J w H R rfl
    exact ⟨c,P,G.trans Z⟩

#print axioms Stable.power

end Rigid

end Torus.Projection
