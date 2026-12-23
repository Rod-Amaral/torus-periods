import TorusFiveArborShort
namespace Torus.Pencil.Fuse.Arbor
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

structure Ordinary (z:ℕ→ℤ) (B:ℕ) (C:Policy 3) (p:ℤ) (x y:ℕ):Prop where
  site : Site 3 4 B z C
  high : 3<B
  pre : Prefix 3 4 2 z
  base : SameBase z p
  order : (x=18 ∧ y=27) ∨ (x=27 ∧ y=18)
  zero : ∀r:K,r≠0 → fund z C p 0 r=27
  one : fund z C p 1 1=x ∧ fund z C p 1 2=y
  two : ∀r:K,r≠0 → fund z C p 2 r=27

theorem Ordinary.fixed (H:Ordinary z B C p x y) (u:K) (g:d≤2) (r:K):
    fund z C (augment p 2 u) d r=fund z C p d r:=by
  have := H.high
  exact sameFund z C _ _ ((keep p 0 u).symm.of_dvd (pow_dvd_pow _ g))

theorem Ordinary.expense (H:Ordinary z B C p x y) (u:K):
    paid z C (augment p 2 u) 3=153:=by
  rw [pay_next,pay_next,pay_next,H.fixed _ (by decide),H.fixed _ (by decide),H.fixed _ (by decide),
    H.fixed _ (by decide),H.fixed _ (by decide),H.fixed _ (by decide),H.one.1,H.one.2,
    H.zero _ (by decide),H.zero _ (by decide),H.two _ (by decide),H.two _ (by decide)]
  rcases H.order with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl

theorem Ordinary.rows (H:Ordinary z B C p x y) (h u:K):
    LegalRows (shortStart (counts z h p 2) x y u) (layout z C h (augment p 2 u) 1):=by
  intro i
  have V:=registerRow H.site (common H.site.ok.lip H.pre h) (by have:=H.high;omega)
    (H.base.fixed h i u)
  unfold roomAt at V
  rw [H.base.charge _ _ _ _ (by decide),H.base.charge _ _ _ _ (by decide),
    H.fixed _ (by decide),H.fixed _ (by decide),H.one.1,H.one.2] at V
  exact V

theorem Ordinary.good (H:Ordinary z B C p x y) (h:K): valid6 (counts z h p 2) x y:=by
  constructor
  · intro i u W
    have V:ActiveAt z h i (augment p 2 u) 1:=(active _ _ _ _ 1).mpr W
    have T (r:K) (N:r≠0):3*beam (counts z h p 2) i u r≤fund z C p 1 r:=by
      have A:=creditAt H.site.state (by have:=H.high;omega) V r (.inl N)
      rw [H.base.charge _ _ _ _ N,H.fixed _ (by decide)] at A
      omega
    have L:=T 1 (by decide)
    have R:=T 2 (by decide)
    rw [H.one.1] at L
    rw [H.one.2] at R
    omega
  intro u i N
  have V:=H.rows h u i
  rw [N] at V
  exact Bool.noConfusion (show false=true from V)

theorem Ordinary.shapes6 (H:Ordinary z B C p x y) (h:K):
    recorded6 (counts z h p 2) x y:=by
  have W:=H.good h
  have T (i:K):Listed (counts z h p 2 i):=
    choices H.site.state (Nat.zero_le B) (first_blocks H.site.ok.lip h i p) (H.base h i)
  obtain ⟨a,b,A⟩:=T 0
  obtain ⟨c,d,C⟩:=T 1
  obtain ⟨e,f,F⟩:=T 2
  have J:counts z h p 2=panel a b c d e f:=by
    funext j u
    rcases digits j with rfl|rfl|rfl
    · exact A u
    · exact C u
    exact F u
  rw [J] at W ⊢
  have G:shortCheck x y:=by
    rcases H.order with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact shortLeft
    exact shortRight
  exact G a b c d e f W



theorem Ordinary.sizes (H:Ordinary z B C p x y) (h u:K):
    Wing.strip z h p 2 u=3*units6 (design6 z p x y h u):=by
  rw [←total_strip]
  exact (H.shapes6 h).2 u

theorem Ordinary.far (H:Ordinary z B C p x y) (h u r:K):
    farther z h (augment p 2 u) 2 r=3*beam (pop6 (design6 z p x y)) h u r:=by
  unfold farther Wing.strip
  have P (g s:K):bulk z g (augment (augment p 2 u) 2 s) 3=Wing.strip z g p 2 (u+s):=
    sum_congr rfl fun i _=>hits_eq _ _ _ _ (aug_plus p 2 u s)
  rw [P,P,H.sizes,H.sizes,←mul_add,←sub_eq_add_neg]
  rfl





theorem Ordinary.price (H:Ordinary z B C p x y) (h u:K):
    let N:=pop6 (design6 z p x y)
    fitsRow (layout z C h (augment p 2 u) 1) (9-beam N h u 1) (9-beam N h u 2)
      (48-beam N h u 0) id:=by
  intro N
  have E:=rowEarly (d:=1) H.site.state (by have:=H.high;omega) h (augment p 2 u)
  have S (r:K) (V:r≠0):avail z C h (augment p 2 u) 2 r=9-beam N h u r:=by
    unfold avail N
    rw [H.fixed _ le_rfl,H.two _ V,H.far]
    omega
  have T:remain z C h (augment p 2 u) 2=48-beam N h u 0:=by
    unfold remain N
    rw [H.expense,H.far]
    omega
  rw [←S _ (by decide),←S _ (by decide),←T]
  exact E

theorem Ordinary.priceAt (H:Ordinary z B C p x y) (h u:K)
    (Q:0<units6 (design6 z p x y h u)):
    let N:=pop6 (design6 z p x y)
    beam N h u 1≤9 ∧ beam N h u 2≤9:=by
  have F:=H.sizes h u
  obtain ⟨i,P⟩:∃i:K,0<hits z h i (augment p 2 u) 3:=by
    by_contra! L
    have B:Wing.strip z h p 2 u=0:=sum_eq_zero (s:=univ) (fun i _=>Nat.eq_zero_of_le_zero (L i))
    omega
  have T:=census z h i (augment p 2 u) 1
  obtain ⟨v,V⟩:∃v:K,0<points (layout z C h (augment p 2 u) 1 i v):=by
    by_contra! L
    simp only [layout,nextSize] at L
    rw [sum_eq_zero (fun v _=>Nat.eq_zero_of_le_zero (L v))] at T
    exact P.ne T
  obtain ⟨X,Y,_⟩:=atEntry (d:=1) H.site.state (by have:=H.high;omega) h i _ v V
  have F1:=low_fund z C (augment p 2 u) 2 1
  have F2:=low_fund z C (augment p 2 u) 2 2
  rw [show (1:ℕ)+1=2 from rfl,H.far] at X Y
  dsimp only
  omega

#print axioms Ordinary.far
#print axioms Ordinary.price
#print axioms Ordinary.priceAt

end Torus.Pencil.Fuse.Arbor
