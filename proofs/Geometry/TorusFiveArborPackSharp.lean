import TorusFiveArborPackSpread
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι} {u v w:κ}
variable {c:ι→ℕ} {R T U V X Y:ℤ} {z:ℕ→ℤ}

namespace Packing
open Torus.Branch
variable {F:ι→ℕ} {cols heights:ι→ℤ} {S:Finset ι} {t:ℕ}

theorem exceptZero (f:ℕ→ℕ) (n:ℕ):
    (∑r:ZMod p,f (if r=0 then n+1 else n))=f (n+1)+(p-1)*f n:=by
  rw [←add_sum_erase _ _ (mem_univ (0:ZMod p)),ite_eq_left rfl]
  congr 1
  let V:Finset (ZMod p):=univ.erase 0
  have H:V.card=p-1:=by simp [V,card_erase_of_mem,ZMod.card]
  calc
    _ = ∑_r∈V,f n:=sum_congr rfl (fun r hr=>by rw [ite_eq_right (mem_erase.mp hr).1])
    _ = _:=by rw [sum_const,H,smul_eq_mul]

theorem realize (S:Finset ι) (G:threshold p a n≤S.card):
    ∃X:ι→ℤ,n≤need p a S X:=by
  induction a generalizing n S with
  | zero=>exact ⟨fun _=>0,G⟩
  | succ a ih=>
    cases n with
    | zero=>exact ⟨fun _=>0,Nat.zero_le _⟩
    | succ n=>
      let f:=fun r:ZMod p=>if r=0 then n+1 else n
      have P:(∑r:ZMod p,threshold p a (f r))≤S.card:=by
        unfold f
        rw [exceptZero]
        simpa [threshold] using G
      obtain ⟨C,B⟩:=distribute _ P
      choose L K using (fun r=>ih _ (B r))
      obtain ⟨X,T⟩:=assemble (S:=S) (a:=a) C L
      refine ⟨X,?_⟩
      change n<need p (a+1) S X
      rw [need,←not_le,ceil_iff,not_le]
      apply lt_of_lt_of_le _ (sum_le_sum (s:=univ) (fun r _=>(K r).trans (T r)))
      have E:=exceptZero (p:=p) id n
      simp only [id_eq] at E
      unfold f
      rw [E,Nat.sub_mul,one_mul,mul_comm p]
      have:=Nat.le_mul_of_pos_right n (prime p).pos
      omega

theorem sharp (S:Finset ι):
    (∀X:ι→ℤ, Fits p a S X n) ↔ S.card<threshold p a (n+1):=by
  constructor
  · intro H
    by_contra! L
    obtain ⟨X,B⟩:=realize S L
    have:=packed_iff.mp (H X)
    omega
  intro T X
  apply packed_iff.mpr
  have B:=(lower_size (p:=p) (a:=a) S X).trans_lt T
  have:=(increasing p a).lt_iff_lt.mp B
  omega

theorem single (S:Finset ι):
    (∀X:ι→ℤ, Fits p a S X 1) ↔ S.card≤1+a*(p-1):=by
  rw [sharp,second]
  omega

#print axioms sharp
#print axioms single

end Packing

end Torus.Compression
