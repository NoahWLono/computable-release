# The Undecidability of Eventual Disclosure

A custodian can check a finite request to open an encrypted message even when no algorithm can decide, for every program, whether such a request will ever succeed. This Lean 4 project implements that distinction. It also proves exactly how the probability of obtaining an opening changes an observer's chance of guessing the message.

[Read the paper (PDF)](paper/Noah%20Weinberger%20%2B%20GPT%206.2%20Astra.pdf) · [LaTeX source](paper/Noah%20Weinberger%20%2B%20GPT%206.2%20Astra.tex)

**Noah Weinberger + GPT 6.2 Astra** · 3 December 2026

## Constructions

- **Witness-gated envelope.** The sender masks an n-bit message with a fresh uniform pad and publishes the ciphertext and policy. A custodian holds the pad and checks a submitted certificate against the stored policy. A leaf checks a bounded program evaluation. AND takes two certificates. OR takes a certificate for either branch.
- **Two-custodian release.** The sender uses two independent pad shares. Each custodian checks its own certificate before releasing its share. Someone who sees the ciphertext and then chooses one share to inspect still gets exactly the same observation distribution for either message. Two shares recover the message.
- **Four-ticket experiment.** A public random ticket always grants, always denies, or consults a bounded program evaluation. Two of the four tickets consult the program. After seeing the ciphertext and the response, an observer guesses a uniform challenge bit.

The first two protocols are pure functions over explicit key material and policy data. The demo samples its keys from `/dev/urandom` and runs the parties in one process. The mathematical experiment assumes private custody and independent one-use keys. Its observation model covers the ciphertext, certificate history, and any authorized release. A deployment would also need to protect the custody state, authenticate headers, and distribute keys.

## Main results

For two distinct messages, fix a public submission strategy with a finite query budget. Its next certificate may depend on the ciphertext and previous denials. The **optimal probability of guessing the challenge bit is exactly 1/2 + Pr[grant]/2**. This includes the actual pad in the view on a grant. With no grant, the two challenge worlds have identical transcripts.

In the four-ticket experiment the optimal finite-horizon score stabilizes at **5/8** if the program runs forever and **7/8** if it halts. A total computable estimator with error strictly below **1/8** on every program would decide halting. Always predicting **3/4** attains the threshold. The same executable guessing rule achieves both optimal scores. The uncomputable task is to forecast its eventual success from the program.

The offline theorem covers a public encoder with a computably bounded, finite, nonempty uniform coin space. Perfect decoding on every halting instance would separate the two ciphertext supports. Perfect hiding on every nonhalting instance would make them overlap. A finite search for overlap would decide halting.

| Result | Lean source |
| --- | --- |
| Bound verifier, recognizability and absence of a computable complete cutoff | [Computability.lean](Release/Computability.lean) |
| AND/OR certificates, adaptive submissions, custody API | [Protocol.lean](Release/Protocol.lean), [Envelope.lean](Release/Envelope.lean) |
| Equality of event counts and exact optimal guessing | [Hiding.lean](Release/Hiding.lean), [Adaptive.lean](Release/Adaptive.lean) |
| Exact secrecy after a ciphertext-dependent choice of one share | [Split.lean](Release/Split.lean) |
| Finite ticket games, stabilization and the sharp estimation bound | [Portfolio.lean](Release/Portfolio.lean), [Limit.lean](Release/Limit.lean) |
| Offline impossibility by a computable support test | [Offline.lean](Release/Offline.lean) |

## Reproduce

Use Elan and Lake with the checked-in Lean 4.24.0 toolchain and dependency manifest. To download the mathlib build artifacts used here and check the project, run these commands at the repository root.

```sh
lake exe cache get Mathlib.Computability.Halting Mathlib.SetTheory.Cardinal.Finite Mathlib.Algebra.Order.BigOperators.Group.Finset Mathlib.Data.Fintype.Card
make check
```

`make check` builds the library, runs the examples in [Audit.lean](Audit.lean), prints the axiom dependencies of the main results, and exercises the demo. The demo needs a Unix-like system with `/dev/urandom`. To build only the proofs, run `make proofs`. To rebuild the PDF, install Tectonic and run `make paper`.

```sh
lake env lean --run Demo.lean 3 65
lake env lean --run Demo.lean 4 65
lake env lean --run Demo.lean lottery 1 1
```

The first two commands submit certificates for the same sample policy on separate, freshly masked copies of byte 65. At bound 3 the certificate is denied. At bound 4 it returns the opening and recovers 65. The third command draws a ticket and a one-bit pad and reports the outcome. Evaluation bounds are indices of mathlib's evaluator. They do not specify elapsed time.

## Original paper

Yue Zhang, *What AI Cannot Solve: Rethinking the Foundations of Cryptography*, arXiv:2611.41407v1, 30 November 2026. Section 4 motivates the use of finite execution witnesses and identifies the gap between worst-case undecidability and cryptographic security on generated instances. The paper here uses Shannon secrecy for message hiding and proves a worst-case undecidability result about disclosure. [Original paper](https://arxiv.org/abs/2611.41407v1)
