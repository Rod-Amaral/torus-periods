import TorusFiveShadeCells
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {p a n : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
local notation "F" => ZMod p
variable {d D t x y b:ℕ} {r i j l C B:ZMod p} {A N:ℕ} {Z:ℕ→ℤ} {f:ℕ→ZMod p}


theorem PartialPrefix.step (lip:Lip p z) (u:PartialPrefix p (a+1) d z f C)
    (many:∀i:F,Majority p a (f ∘ put i) C)
    (small:∀x<p^(a+1),f x=C → 2*p*load (a+1) d r z x≤p^a) (i:F) :
    PartialPrefix p a d (child z i) (f ∘ put i) C := by
  obtain ⟨x₀,h₀,e₀⟩:=(all_majority many).present
  let w (x:ℕ) := (z x-z x₀)/(p:ℤ)^d
  have rep (x:ℕ) (hx:x<p^(a+1)) (e:f x=C) : (p:ℤ)^d*w x=z x-z x₀ :=
    Int.mul_ediv_cancel' (u _ h₀ e₀ _ hx e)
  let g (l:F) (x:ℕ) := (w (put l x):F)-r*l
  have test {s l:F} {x y:ℕ} (hx : x<p^a) (hy : y<p^a) (e:f (put s x)=C) (m:f (put l y)=C) :
      matchAt p d 0 r ((put l y:ℤ)-put s x) (z (put l y)-z (put s x)) ↔ g l y=g s x := by
    have rel : z (put l y)-z (put s x)=(p:ℤ)^d*(w (put l y)-w (put s x)) := by
      rw [mul_sub,rep _ (put_lt l hy) m,rep _ (put_lt s hx) e]; ring
    rw [matchAt,rel,mul_assoc,show 0+1+d=d+1 by omega,pow_succ]
    have ne := pow_ne_zero d (Int.natCast_ne_zero.mpr (prime p).ne_zero)
    rw [show ∀ v w:ℤ, (p:ℤ)^d*v ≡ (p:ℤ)^d*w [ZMOD (p:ℤ)^d*p] ↔ v ≡ w [ZMOD (p:ℤ)] from
      fun _ _ => ⟨Int.ModEq.mul_left_cancel' ne,fun h => h.mul_left'⟩,
      ←ZMod.intCast_eq_intCast_iff]
    simp only [Int.cast_sub,Int.cast_mul,Int.cast_natCast,put_cast,ZMod.natCast_zmod_val,g]
    constructor <;> intro k <;> linear_combination k
  choose L big using fun l:F=>large_cell (g l) (many l)
  have sep {i s:F} {x:ℕ} (hx:x<p^a) (e:f (put i x)=C) (E:L s=g i x) : s=i := by
    by_contra ne
    have B:=small _ (put_lt i hx) e
    rw [load_step lip] at B
    apply (big s).not_ge
    refine le_trans (Nat.mul_le_mul_left _ (le_trans ?_ (Nat.le_add_right _ _))) B
    apply le_trans _ (single_le_sum (f:=mass p a d z i x r) (fun _ _=>Nat.zero_le _) (mem_univ s))
    unfold mass
    rw [←card_filter]
    apply card_le_card
    intro y hy
    obtain ⟨v,m,Fy⟩:=mem_filter.mp hy
    exact mem_filter.mpr ⟨v,ne,(test hx (mem_range.mp v) e m).mpr (Fy.trans E)⟩
  have inj:Function.Injective L:=by
    intro s t e
    obtain ⟨x,hx⟩:=card_pos.mp (show 0<((range (p^a)).filter (fun x=>
      (f ∘ put t) x=C ∧ g t x=L t)).card from Nat.pos_of_ne_zero (fun q=>by
        have g:=big t;rw [q,mul_zero] at g;omega))
    obtain ⟨h,m,v⟩:=mem_filter.mp hx
    exact sep (i:=t) (mem_range.mp h) m (e.trans v.symm)
  have fixed (x:ℕ) (hx:x<p^a) (e:f (put i x)=C) : (w (put i x):F)=L i+r*i:=by
    obtain ⟨l,E⟩:=Finite.injective_iff_surjective.mp inj (g i x)
    have li:=sep (s:=l) hx e E
    subst l
    exact sub_eq_iff_eq_add.mp E.symm
  intro x hx ex y hy ey
  have eq := (ZMod.intCast_eq_intCast_iff _ _ p).mp ((fixed x hx ex).trans (fixed y hy ey).symm)
  obtain ⟨c,hc⟩ := Int.modEq_iff_dvd.mp eq
  refine ⟨c,?_⟩
  apply mul_left_cancel₀ (Int.natCast_ne_zero.mpr (prime p).ne_zero)
  rw [←dy lip]
  linear_combination rep _ (put_lt i hx) ex - rep _ (put_lt i hy) ey + (p:ℤ)^d*hc

#print axioms PartialPrefix.step

end Torus.Pencil
