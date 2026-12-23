import TorusFiveArborLayersOne
namespace Torus.Projection.Energy.Fill
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι κ:Type} {f:ι→Point} {V:Finset ι}
variable {t c x y:ℤ} {P Q:Point} {W:Finset Point}


namespace Rect
variable {q l h i j:ℕ} {A B:Point}

variable {u v w:Play m} {g h₁:Play n} {D E:Play m→Play n→ℤ}


namespace Layers
open Genuine
variable {F G:ι→Point} {x₀ y₀:ι} {R:Root p (p*m)} {Z:Play (p*m)→Play n→ℤ} {X Y:Play (p*m)}

theorem line (hp:p.Prime) (a:ℕ):Complete (p^a) 1:=by
  intro X H L
  exact single_factor hp ((all_one (Nat.pow_pos hp.pos) (by decide)).span.sub H.span)
    (fun u v=>sub_nonneg.mpr (L u v))

theorem rectangle (hp:p.Prime) (hq:q.Prime) (a b:ℕ):Complete (p^a) (q^b):=by
  induction a generalizing b with
  | zero=>rw [pow_zero];exact (line hq b).swap
  | succ a ih=>
    induction b with
    | zero=>rw [pow_zero];exact line hp _
    | succ b ih'=>
      rw [pow_succ' p,pow_succ' q]
      apply pair_step (root_power hp a) (root_power hq b) (Nat.pow_pos hp.pos) (Nat.pow_pos hq.pos)
      · rw [←pow_succ'];exact ih _
      rw [←pow_succ'];exact ih'

theorem partial_sheet (hp:p.Prime) (hq:q.Prime) (C:(p^a).Coprime (q^b))
    (H:Fill.Thin (p^a*q^b) f V):FullCount (p^a*q^b) 1 f V:=by
  apply completed C (Nat.pow_pos hp.pos) (Nat.pow_pos hq.pos)
  have L:=demand_positive C H
  have K:∀u v,tally (p^a) (q^b) f f V u v≤1:=by
    intro u v
    have X:=L u v
    simp only [demand,Nat.cast_one] at X
    exact sub_nonneg.mp X
  unfold demand
  simpa only [Nat.cast_one,tally] using rectangle hp hq a b _ (collected _ _ f f V) K

theorem lift_right (hm:0<m) (hn:0<n) (H:Made 1 n (Slice D u)):
    Made m n (fun _ v=>D u v):=by
  obtain ⟨α,V,f,_,K⟩:=row_supply hn H
  simp only [K]
  exact Made.sum (F:=fun i _ v=>hit v (f i)) (fun _ _=>all_left hm _)

theorem deficit_one (hp:p.Prime) (hq:q.Prime)
    {X:Play (p^a)→Play (q^b)→ℤ} {T:Play (q^b)→ℤ}
    (S:Span (p^a) (q^b) X) (P:Positive X)
    (H:Made (p^a) (q^b) (fun u v=>T v-X u v)) (L:∀v,T v≤1):
    Made (p^a) (q^b) X:=by
  have A:=Nat.pow_pos hp.pos (n:=a)
  have B:=Nat.pow_pos hq.pos (n:=b)
  have K:Span (p^a) (q^b) (fun _ v=>T v):=by
    simpa only [sub_add_cancel] using H.span.add S
  have Y:Span (p^a) (q^b) (fun _ v=>1-T v):=(all_one A B).span.sub K
  have J:Positive (fun _:Play (p^a)=>fun v=>1-T v):=fun _ v=>sub_nonneg.mpr (L v)
  have F:=lift_right A B (slice_supply hq Y J (fixed _ 0))
  have Z:Made (p^a) (q^b) (fun u v=>1-X u v):=by
    convert F.add H using 1
    funext u v;ring
  have R:=rectangle hp hq a b _ Z (by intro u v;have:=P u v;omega)
  simpa using R

end Layers


end Rect

end Torus.Projection.Energy.Fill
