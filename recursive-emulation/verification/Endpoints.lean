import RecursiveResults

#check Paper.main
#check Live.Reader.certificate
#check Live.Reader.main
#check Live.Reader.by_deadline
#check Live.Reader.trace_prune
#check Live.Reader.compile
#check Live.Reader.regular_domain
#check Live.Reader.regular_inverse
#check Live.Reader.linear
#check Live.Reader.scan_correct
#check Live.Reader.scan_bound
#check Live.Reader.marked
#check Live.Reader.commands
#check Live.Reader.lamp_table
#check Live.Downward.walk_successor
#check Live.Stream.universality
#check Live.Stream.source_exact
#check Live.Stream.stable
#check Live.Stream.frame_unique
#check Live.Stream.signal_matches
#check Live.Stream.at_sound
#check Live.Stream.at_sweep
#check LiveRegularTarget.main
#check LiveRegularTarget.layout
#check LiveRegularTarget.Uniform.hard
#check Live.Timing.stream
#check Live.Timing.queries
#check Live.Timing.calls
#check Live.Timing.one
#check Live.Timing.depth_at
#check Live.Timing.dispatch
#check Live.Timing.alarm_on
#check Live.Timing.seek
#check Live.Timing.continuation
#check Live.HeadOrder.sound
#check Live.HeadOrder.stop_iff
#check Live.HeadOrder.split_run
#check Live.HeadOrder.starvation
#check Live.HeadOrder.not_fair
#check Live.LazyTable.Lane.unique
#check Live.LazyTable.align_lane
#check Live.LazyTable.Search.sound
#check Live.LazyTable.Search.unique
#check Live.LazyTable.search_bank
#check Live.LazyTable.Round.keeps
#check Live.LazyTable.one
#check Live.LazyTable.orbit
#check Live.LazyTable.unrestricted
#check Live.Branch.simple
#check Live.Branch.walk_tracks
#check Live.Branch.one_step
#check Live.Branch.physical
#check Live.Branch.regular
#check Live.Branch.visibility_prune
#check Live.Branch.sweep_family
#check Live.Branch.fair_family
#check Live.Branch.edge
#check Live.Branch.local_extension
#check Live.Branch.exact_cuts
#check Live.gate_on
#check Live.gate_off
#check Live.strip_at
#check Live.mask_at
#check Live.alignment
#check Live.aligned
#check Live.row_link
#check Live.row_block
#check Live.bank_link
#check Live.switch_link
#check Live.Store.presentV
#check Live.Store.presentU
#check Live.install
#check Live.dispatch
#check Live.Flow.lit
#check Live.Flow.unlit
#check Live.Store.library
#check Live.Store.pop
#check Live.Store.continuation
#check Live.Store.seek
#check Live.flow_rep
#check Live.flow_step
#check Live.one_step
#check Live.recursive_step
#check Live.LateLink.iter_trace
#check Live.recursive_orbit
#check Live.successor_shrink
#check Live.query_bound
#check Live.readCall_reach
#check Live.decode_ctx
#check Live.query_sound
#check Live.read_prefix
#check Live.exact_reach
#check Live.physical_call
#check Live.persist
#check Live.fair_prefix
#check Live.call_explicit
#check Live.Universal.linear
#check Live.Universal.outputs_iff
#check Live.Universal.via_clock
#check Live.Universal.all_functions
#check Live.Universal.via_sweep
#check Live.Universal.via_fair
#check Live.Universal.recursive_universality
#check Live.successor_prune
#check Live.iter_prune
#check Live.iter_occ
#check Live.same_address
#check Live.prune_normal
#check Live.Flow.replace_head_marker
#check Live.Flow.marker_independence
#check Live.alarm_on
#check Live.alarm_off
#check Live.detect_iff
#check Live.detect_prune
#check Live.accepts_sound
#check Live.accepts_after
#check Live.accepts_exact
#check Live.accepts_record
#check Live.Simple.step
#check Live.Simple.seq
#check Live.Simple.guard
#check Live.Simple.alt
#check Live.Simple.loop
#check Live.Simple.until
#check Live.Simple.strict_occ
#check Live.Simple.pullback
#check Live.simple_successor
#check Live.detect_regular
#check Live.test_regular
#check Live.Universal.test_iff
#check Live.Universal.test_record
#check Live.Universal.test_sweep
#check Live.Universal.test_fair
#check Live.Universal.regular_universality
#check Live.Limits.every_entry
#check Live.Limits.every_entry_physical
#check StarlingAlgebra.model
#check Shield.kept
#check Shield.Dark.cone
#check Shield.old_stable
#check Shield.tag_stable
#check Shield.Book.seek
#check Shield.enabled
#check Shield.disabled
#check Shield.decompose
#check Shield.sound
#check Shield.persist
#check Shield.closed
#check Shield.one_choice
#check Shield.interval
#check Shield.futures
#check Shield.occurs
#check Shield.stack_correct
#check Shield.decode_ctx
#check Shield.tape_readout
#check Shield.linear_size
#check Shield.branch_bound
#check Shield.mode_bound
#check Shield.starvation
#check Shield.fair_progress
#check Shield.canonical_progress
#check Shield.avoidance
#check Shield.avoid_right
#check Shield.run_unique
#check Shield.query_iff
#check Shield.query_legal
#check Shield.query_fair
#check Shield.no_total_coverage
#check Shield.FiniteBranching.path_exact
#check Shield.FiniteBranching.source_iff
#check Shield.FiniteBranching.length_bound
#check Shield.FiniteBranching.encode_unique
#check Shield.FiniteBranching.parse_encode
#check Shield.FiniteBranching.visible_exact
#check Shield.FiniteBranching.occurs_iff
#check Shield.FiniteBranching.vertex_iff
#check Shield.FiniteBranching.edge_iff
#check Shield.FiniteBranching.graph_through
#check Shield.FiniteBranching.canonical_graph
#check Shield.FiniteBranching.all_tables
#check Shield.FiniteBranching.encode_prefix
#check Shield.FiniteBranching.action_exact
#check Shield.FiniteBranching.futures
#check Shield.FiniteBranching.one_action
#check Shield.FiniteBranching.boundary
#check Shield.FiniteBranching.binary_prefix
#check Shield.FiniteBranching.exits
#check Shield.FiniteBranching.readSite_iff
#check Shield.FiniteBranching.mem_nodes
#check Shield.FiniteBranching.mem_links
#check Shield.FiniteBranching.extracted_graph
#check Shield.FiniteBranching.local_step
#check Shield.FiniteBranching.continuation
#check DirectCertified.universality
#check DirectNesting.checkpoint_off_root
#check DirectNesting.strict_ancestry
#check MultiwayGhost.scan_all_unsound
#check OffRouteSignal.always_live
#check OffRouteSignal.scan_any_subtree_fails
#check OffRouteSignal.concrete
#check Shield.DecodedGraph.vertex_exact
#check Shield.DecodedGraph.edge_exact
#check Shield.DecodedGraph.graph_through
#check Shield.DecodedGraph.canonical_graph
#check Shield.accepts_iff
#check Shield.accepts_regular
#check Shield.schedules_differ
#check Shield.Sweep.opening
#check Shield.Sweep.eventual
#check Shield.Sweep.recover
#check Shield.Universal.via_sweep
#check Shield.Universal.via_clock
#check Shield.Universal.via_fair
#check Shield.Universal.all_functions
#check Shield.Universal.linear
#check Shield.Universal.code_inj
#check Shield.Universal.problem_code
#check Shield.Universal.dictionary
#check Shield.Universal.primitive
#check Shield.Universal.seeded_test
#check Shield.Universal.regular_re
#check Shield.Universal.one_fixed_target
#check Shield.Universal.lift_reduction
#check Shield.Universal.undecidable
#check Shield.Universal.re_complete
#check Shield.Universal.durable
#check Shield.Universal.uniform_compiler
#check Shield.Universal.Copier.uniform_bound
#check Shield.Universal.Copier.no_wrapper
#check Shield.Universal.Copier.no_valid_reduction
#check Shield.Universal.Copier.splitting_regular
#check Shield.Universal.Copier.no_splitting
#check Shield.Universal.Copier.separation
#check Shield.Blind.At.step
#check Shield.Blind.locate
#check Shield.Blind.Link.activity
#check Shield.Blind.Link.replay
#check Shield.Blind.correct
#check Shield.Blind.activities
#check Shield.Blind.no_common_marker
#check Shield.Blind.no_common_record
#check Shield.Blind.same_profile
#check Shield.Blind.no_activity_locator
#check Shield.Switch.inactive
#check Shield.Switch.activated
#check Shield.Switch.active
#check Shield.Switch.safe
#check Shield.Switch.unique_port
#check Shield.Switch.stable
#check Shield.Switch.reachable
#check Shield.Switch.flip_bit
#check DepthS.Interpreter.Explicit.universal
#check DepthS.Interpreter.Explicit.functions
#check DepthS.Interpreter.Explicit.languages
#check DepthS.Interpreter.Explicit.first
#check DepthS.Interpreter.Explicit.load_program
#check DepthS.Interpreter.Explicit.writes
#check DepthS.Interpreter.Explicit.unpack_pack
#check DepthS.Interpreter.Shared.check_iff
#check DepthS.Interpreter.Shared.builds
#check DepthS.Interpreter.Decision.size
#check DepthS.Interpreter.Decision.trace
#check DepthS.Interpreter.Decision.detects
#check DepthS.Interpreter.Decision.halts
#check DepthS.Interpreter.Decision.post
#check DepthS.Interpreter.Decision.layout
#check DepthS.Interpreter.Decision.complete
#check DepthS.Interpreter.Decision.hard
#check DepthS.Interpreter.Post.universal
#check DepthS.Interpreter.Post.complete
#check DepthS.Interpreter.Post.comparison
#check DepthS.Interpreter.Post.unary
#check DepthS.Interpreter.Post.substitution
#check DepthS.Interpreter.Post.layout
#check DepthS.Interpreter.Post.constants
#check DepthS.Interpreter.Post.all
#check DepthS.Interpreter.Post.oneWay
#check DepthS.Interpreter.Post.simulate
#check DepthS.Interpreter.Post.report
#check DepthS.Interpreter.Post.limited
#check DepthS.Interpreter.Post.pullback
#check DepthS.Interpreter.Post.hardness
#check DepthS.Interpreter.Post.physical_tape
#check DepthS.Interpreter.Macro.Source.advance
#check DepthS.Interpreter.Macro.Source.stopped
#check DepthS.Interpreter.Macro.Source.atEnd
#check DepthS.Interpreter.Macro.Source.reflect
#check DepthS.Interpreter.Macro.Source.erase
#check DepthS.Interpreter.Macro.Net.proceed
#check DepthS.Interpreter.Macro.perform
#check DepthS.Interpreter.Macro.readOk
#check DepthS.Interpreter.Macro.writeOk
#check DepthS.Interpreter.dimensions
#check DepthS.Interpreter.serial
#check DepthS.Interpreter.first
#check DepthS.Interpreter.halts
#check DepthS.Interpreter.returns
#check DepthS.Interpreter.computes
#check DepthS.Interpreter.from_table
#check DepthS.Interpreter.ordered
#check DepthS.Interpreter.initial_ok
#check DepthS.Interpreter.deterministic
#check DepthS.Interpreter.simulate
#check DepthS.Interpreter.produce
#check DepthS.Interpreter.reflects
#check DepthS.Interpreter.locateRow
#check DepthS.Interpreter.leftMove
#check DepthS.Interpreter.execute
#check DepthS.Interpreter.dispatch
#check DepthS.Interpreter.jumpTo
#check DepthS.Interpreter.jumpLoop
#check DepthS.Interpreter.roundTrip
#check DepthS.Interpreter.finished
#check DepthS.Control.trace_regular
#check DepthS.SerialIO.one_way
#check DepthS.SerialIO.Realizes.domain
#check DepthS.SerialIO.Realizes.permanent
#check DepthS.Reference.simulation
#check DepthS.Reference.replay
#check DepthS.Reference.agrees_iff
#check DepthS.Reference.check_iff
#check DepthS.SerialIO.write_all
#check DepthS.SerialIO.read_all
#check DepthS.SerialIO.sufficient
#check DepthS.Address.postorder
#check DepthS.Address.first_iff
#check DepthS.Address.sites
#check DepthS.Address.total
#check DepthS.Address.antisymm
#check DepthS.Address.trans
#check DepthS.Address.refl
#check DepthS.Address.First.unique
#check DepthS.universality
#check DepthS.Computes.domain
#check DepthS.Computes.permanent
#check DepthS.regular_alarm
#check DepthS.literal
#check DepthS.slide_code
#check DepthS.slide_iff
#check DepthS.lengths
#check DepthS.parse_iff
#check DepthS.first_stop
#check DepthS.fixed_layout
#check DepthS.Dictionary.linear
#check DepthS.Dictionary.primitive
#check DepthS.exact_source
#check DepthS.complete_at
#check DepthS.re_complete
#check DepthS.regular_re
#check DepthS.innermost
#check DepthS.Codebook.one
#check DepthS.Codebook.all_steps
#check DepthS.Codebook.completed
#check DepthS.Codebook.checkpoint
#check DepthS.Codebook.exclusive
#check DepthS.Codebook.exactly_once
#check DepthS.Codebook.at_fire
#check DepthS.Codebook.fire_bounds
#check DepthS.Codebook.interval
#check DepthS.Codebook.unbounded_gaps
#check DepthS.Codebook.fired_iff
#check DepthS.Codebook.call_timed
#check DepthS.Codebook.elapsed_bounds
#check DepthS.triangle_eq
#check DepthS.Codebook.flat_space
#check DepthS.Codebook.shared_space
#check DepthS.Codebook.space_at_call
#check DepthS.prune_eq
#check DepthS.Codebook.reader_visits
#check DepthS.Machine.dimensions
#check DepthS.Machine.capacity
#check DepthS.Machine.exact
#check DepthS.Machine.emits
#check DepthS.direct_halt
#check DepthS.post_halt
#check DepthS.Split.regular
#check DepthS.Split.bounded
#check DepthS.Split.separation
#check DepthS.Split.same_order
#check DepthS.Control.same_scheduler
#check DepthS.Control.same_run
#check DepthS.Control.regular
#check DepthS.Control.bounded
#check DepthS.Control.separation
#check DepthS.Race.inner
#check DepthS.Branch.Align.sound
#check DepthS.Branch.Align.lift
#check DepthS.Branch.Align.exact
#check DepthS.Branch.Align.visible_iff
#check DepthS.Branch.Align.unique
#check DepthS.Branch.Reach.genuine
#check DepthS.Branch.Twins.simulates
#check DepthS.Branch.Twins.exact_source
#check DepthS.Branch.Machine₂.capacity
#check DepthS.Branch.Machine₂.multiway
#check DepthS.Branch.Machine₂.every_cut
#check DepthS.Branch.Machine₂.observes
#check DepthS.Branch.Machine₂.raw
#check DepthS.Branch.Machine₂.expose
#check DepthS.Branch.Machine₂.reach_token
#check DepthS.Branch.regular_query
#check DepthS.Branch.regular_history
#check DepthS.Branch.regular_visible
#check DepthS.Branch.regular_token
#check DepthS.Branch.any_token
#check DepthS.Branch.Fuel.accounting
#check DepthS.Branch.Align.escape
#check DepthS.Branch.Align.infinite
#check DepthS.Branch.Align.stream
#check DepthS.Branch.Align.realize
#check DepthS.Branch.Machine₂.infinite_cuts
#check DepthS.Branch.Machine₂.single_branch
#check DepthS.Branch.Machine₂.all_branches
#check DepthS.Branch.Machine₂.may
#check DepthS.Branch.Machine₂.must
#check DepthS.Branch.Machine₂.permanent
#check DepthS.Branch.Line.race
#check DepthS.Branch.Align.compare
#check DepthS.Branch.Align.replay
#check DepthS.Branch.Machine₂.linear_graph
#check DepthS.Branch.Machine₂.line_total
#check DepthS.Branch.Machine₂.line_exact
#check DepthS.Branch.Align.receipts_exact
#check DepthS.Branch.Machine₂.line_output
#check DepthS.Branch.Machine₂.literal_history
#check DepthS.Physical.walk_enc
#check DepthS.Physical.tape
#check DepthS.Codebook.physical_history
#check DepthS.Codebook.at_receipt
#check DepthS.same_interface
#check DepthS.Branch.Machine₂.physical_edge
#check DepthS.Branch.Machine₂.message_contents
#check DepthS.Branch.Machine₂.projected
#check DepthS.Branch.Machine₂.beginning
#check DepthS.Branch.Machine₂.first_tape
#check DepthS.Branch.Machine₂.last_tape
#check DepthS.Branch.Machine₂.screen
#check DepthS.Branch.Machine₂.initial_display
#check DepthS.Branch.Machine₂.forward
#check DepthS.Branch.Machine₂.backward
#check DepthS.Branch.Machine₂.finite_future
#check DepthS.Branch.Machine₂.reached
#check DepthS.Branch.Machine₂.outgoing
#check DepthS.Branch.Machine₂.same_vertex
#check DepthS.Branch.Machine₂.quotient_graph
#check DepthS.Branch.Machine₂.all_paths
#check DepthS.Branch.Machine₂.only_paths
#check DepthS.Branch.Machine₂.point_step
#check DepthS.Branch.Machine₂.snapshot_cfg
#check DepthS.Branch.Machine₂.source_future
#check DepthS.Branch.Machine₂.single_contraction
#check DepthS.Branch.Machine₂.first_cfg
#check DepthS.Branch.Machine₂.realize_from
#check DepthS.Branch.Machine₂.configuration_graph
#check DepthS.Branch.Machine₂.configuration_runs
#check DepthS.Inner.diamond
#check DepthS.Inner.confluent
#check DepthS.Limits.unrestricted
#check DepthS.Limits.ordered
#check DepthS.Head.Spine.advance
#check DepthS.Head.uniform
#check DepthS.Head.same_trace
#check DepthS.Head.representation
#check DepthS.Head.silent
#check DepthS.Head.bounded
#check DepthS.Head.trace_regular
#check DepthS.Head.eventual_regular
#check DepthS.Head.primitive
#check DepthS.Head.separation
#check DepthS.Local.strikes
#check DepthS.Local.selects
#check DepthS.Local.inspect
#check DepthS.Local.stop_iff
#check DepthS.Local.report
#check DepthS.Local.short_log
#check DepthS.Local.transcript
#check DepthS.Local.agreement
#check DepthS.Local.literal_log
#check DepthS.Interpreter.Explicit.local_readout
#check DepthS.Interpreter.Explicit.online
#check DepthS.Interpreter.Explicit.prefix_languages
#check DepthS.Interpreter.Script.writes
#check DepthS.Interpreter.Script.correct
#check DepthS.Interpreter.Complement.size
#check DepthS.Interpreter.Complement.correct
#check DepthS.Interpreter.Complement.last
#check DepthS.Interpreter.Complement.at_redex
#check Live.Branch.Raw.first_change
#check Live.Branch.Raw.graph
#check Live.Branch.Raw.later
#check Live.Branch.Raw.isolated
#check Live.Branch.Raw.interpolate
#check Live.Branch.Raw.concatenate
#check Live.Branch.Raw.changed
#check Live.Branch.Raw.wait_at
#check Live.Branch.Raw.Delay.projects
#check Live.Branch.Raw.Delay.transfer
#check Live.Branch.Raw.schedule
#check Live.Branch.Raw.serialize
#check Live.Branch.Raw.all_trees
#check Live.Branch.Raw.has_branch
#check Live.Branch.Raw.one_path
#check Live.Branch.Raw.config_paths
#check Live.Branch.Raw.separate
#check Live.Branch.Raw.exact_read
#check Live.Branch.Raw.count_bound
#check Live.Branch.Raw.Uniform.bounded
#check Live.Branch.Raw.Uniform.graph
#check Live.Branch.Raw.Uniform.sound_all
#check Live.Branch.Raw.Uniform.downstream
#check Live.Branch.Raw.Uniform.lift_path
#check Live.Branch.Raw.Uniform.present_regular
#check Live.Branch.Raw.Uniform.pruned
#check Live.Branch.Raw.Uniform.persistent
#check Live.Branch.Raw.Uniform.all_trees
#check Live.Branch.Raw.Uniform.schedule
#check Live.Branch.Raw.Uniform.serialize
#check Live.Branch.Raw.Query.Code.measured
#check Live.Branch.Raw.Query.Code.limit
#check Live.Branch.Raw.Query.evaluate
#check Live.Branch.Raw.Query.budget
#check Live.Branch.Raw.Labels.fast
#check Live.Branch.Raw.Labels.scan_eq
#check Live.Branch.Raw.Labels.read_eq
#check Live.Branch.Raw.Labels.label_bound
#check Live.Branch.Raw.Uniform.key_count
#check Live.Branch.Raw.Uniform.evaluation
#check Live.Branch.Raw.Uniform.polynomial
#check Live.Branch.Raw.Uniform.encoded_size
#check Live.Branch.Raw.Uniform.fair_iff
#check Live.Branch.Raw.Uniform.material
#check Live.Branch.Raw.Uniform.freeze
#check Live.Branch.Raw.Uniform.fair_exists
#check Live.Branch.Raw.Uniform.exhaustive
#check Live.Branch.Raw.Uniform.well_formed
#check Live.Branch.Raw.Uniform.inclusion
#check Live.Branch.Raw.Uniform.exact_traces
#check Live.Branch.Raw.Uniform.exact_images
#check Live.Branch.Raw.Uniform.Boundary.word_iff
#check Live.Branch.Raw.Uniform.Boundary.sound
#check Live.Branch.Raw.Uniform.Boundary.config_sound
#check Live.Branch.Raw.Uniform.Boundary.silent_iff
#check Live.Branch.Raw.Uniform.Boundary.forced
#check Live.Branch.Raw.Uniform.Boundary.unique
#check Live.Branch.Raw.Uniform.Boundary.unavoidable
#check Live.Branch.Raw.Uniform.Boundary.unavoidable_forks
#check Live.Branch.Raw.Uniform.Boundary.streams
#check Live.Branch.Raw.Uniform.Boundary.spectrum
#check Live.Branch.Raw.Uniform.Boundary.config_spectrum
#check Live.Branch.Raw.Uniform.Directed.criterion
#check Live.Branch.Raw.Uniform.Directed.exact_chains
#check Live.Branch.Raw.Uniform.Visible.criterion
#check Live.Branch.Raw.Uniform.Visible.image_criterion
#check DepthS.Memory.Monitor.distinguish
#check DepthS.Memory.disjoint
#check DepthS.Memory.common_memory
#check DepthS.Memory.lower_bound
#check DepthS.Memory.unrestricted
#check Live.Branch.Raw.Uniform.Clocks.step_iff
#check Live.Branch.Raw.Uniform.Clocks.reach_iff
#check Live.Branch.Raw.Uniform.Clocks.grow
#check Live.Branch.Raw.Uniform.Clocks.fair_components
#check Live.Branch.Raw.Uniform.Clocks.fair_checkpoints
#check Live.Branch.Raw.Uniform.Clocks.third_moves
#check Live.Branch.Raw.Uniform.Causal.advance
#check Live.Branch.Raw.Uniform.Causal.visible
#check Live.Branch.Raw.Uniform.Causal.sound
#check Live.Branch.Raw.Uniform.Causal.local_step
#check Live.Branch.Raw.Uniform.Causal.next_choice
#check Live.Branch.Raw.Uniform.Causal.exact_future
#check Live.Branch.Raw.Uniform.Causal.common_at
#check Live.Branch.Raw.Uniform.Causal.fair_from
#check Live.Branch.Raw.Uniform.Causal.fair_progress
#check Live.Branch.Raw.Uniform.Causal.fair_stream
#check SpineOrbit.Seed.physical
#check SpineOrbit.Seed.classical_example
#check SpineOrbit.Reader.correct
#check SpineOrbit.Reader.seed
#check SpineOrbit.Reader.classical
#check SpineRegular.regular
#check SpineRegular.separation
#check SpineRegular.challenge_pr
#check SpineSignals.ordered
#check SpineSignals.exact
#check SpineSignals.sound
#check SpineSignals.head_step
#check SpineSignals.live
#check SpineSnapshot.history
#check SpineSnapshot.exact
#check SpineSnapshot.persistent
#check SpineSnapshot.Transducer.pass_ok
#check SpineSnapshot.Transducer.regular
#check DepthS.Interpreter.SpineGuest.universal
#check SpineCounter.Compiler.perform
#check SpineCounter.Compiler.reaches
#check SpineCounter.Compiler.reflect
#check SpineCounter.Compiler.evaluate
#check SpinePush.oneBlock
#check SpinePush.simulation
#check SpinePush.prefix_safe
#check SpinePush.answer
#check SpinePush.unique
#check SpineUniversal.writes
#check SpineUniversal.live
#check SpineUniversal.history
#check SpineUniversal.persistent
#check SpineUniversal.simulation
#check SpineUniversal.top_only
#check SpineUniversal.width
#check SpineUniversal.stack_bound
#check SpineUniversal.detects
#check SpineUniversal.universal
#check SpineUniversal.separation
#check DepthS.Interpreter.ClosedLO.size
#check DepthS.Interpreter.ClosedLO.loaded
#check DepthS.Interpreter.ClosedLO.mirror_step
#check DepthS.Interpreter.ClosedLO.mirror_halt
#check DepthS.Interpreter.ClosedLO.simulate
#check DepthS.Interpreter.ClosedLO.loaded_iff
#check DepthS.Interpreter.ClosedLO.copy
#check DepthS.Interpreter.ClosedLO.stops
#check DepthS.Interpreter.ClosedLO.orient
#check DepthS.Interpreter.ClosedLO.splitPrint
#check DepthS.Interpreter.ClosedLO.writer_states
#check DepthS.Interpreter.ClosedLO.writes
#check DepthS.Interpreter.ClosedLO.transfer
#check DepthS.Interpreter.ClosedLO.back
#check DepthS.Interpreter.ClosedLO.transport
#check DepthS.Interpreter.ClosedLO.output
#check DepthS.Interpreter.ClosedLO.compile
#check DepthS.Interpreter.ClosedLO.functions
#check DepthS.Interpreter.ClosedLO.universal
#check DepthS.Interpreter.ClosedLO.regular
#check DepthS.Interpreter.ClosedLO.separation
#check DepthS.Interpreter.ClosedLO.example_correct
#check StandardS.verified
#check StandardS.parallel_innermost
#check StandardS.streaming
#check StandardS.dynamic
#check StandardS.main
#check Live.Branch.Raw.Uniform.Deterministic.all_orders
#check Live.Branch.OneRoute.universal
#check Live.Branch.OneRoute.joint
#check PureSerial.verified
#check DepthS.Passive.orbit
#check DepthS.Passive.bounded
#check DepthS.Passive.regular
#check DepthS.Passive.separation
#check DepthS.Flexible.universal
#check DepthS.Flexible.periodic_variation
#check DepthS.Flexible.timing
#check StandardS.fair_progress
#check StandardS.address_fair

#print axioms Paper.main
#print axioms Live.Reader.certificate
#print axioms Live.Reader.main
#print axioms Live.Reader.by_deadline
#print axioms Live.Reader.trace_prune
#print axioms Live.Reader.compile
#print axioms Live.Reader.regular_domain
#print axioms Live.Reader.regular_inverse
#print axioms Live.Reader.linear
#print axioms Live.Reader.scan_correct
#print axioms Live.Reader.scan_bound
#print axioms Live.Reader.marked
#print axioms Live.Reader.commands
#print axioms Live.Reader.lamp_table
#print axioms Live.Downward.walk_successor
#print axioms Live.Stream.universality
#print axioms Live.Stream.source_exact
#print axioms Live.Stream.stable
#print axioms Live.Stream.frame_unique
#print axioms Live.Stream.signal_matches
#print axioms Live.Stream.at_sound
#print axioms Live.Stream.at_sweep
#print axioms LiveRegularTarget.main
#print axioms LiveRegularTarget.layout
#print axioms LiveRegularTarget.Uniform.hard
#print axioms Live.Timing.stream
#print axioms Live.Timing.queries
#print axioms Live.Timing.calls
#print axioms Live.Timing.one
#print axioms Live.Timing.depth_at
#print axioms Live.Timing.dispatch
#print axioms Live.Timing.alarm_on
#print axioms Live.Timing.seek
#print axioms Live.Timing.continuation
#print axioms Live.HeadOrder.sound
#print axioms Live.HeadOrder.stop_iff
#print axioms Live.HeadOrder.split_run
#print axioms Live.HeadOrder.starvation
#print axioms Live.HeadOrder.not_fair
#print axioms Live.LazyTable.Lane.unique
#print axioms Live.LazyTable.align_lane
#print axioms Live.LazyTable.Search.sound
#print axioms Live.LazyTable.Search.unique
#print axioms Live.LazyTable.search_bank
#print axioms Live.LazyTable.Round.keeps
#print axioms Live.LazyTable.one
#print axioms Live.LazyTable.orbit
#print axioms Live.LazyTable.unrestricted
#print axioms Live.Branch.simple
#print axioms Live.Branch.walk_tracks
#print axioms Live.Branch.one_step
#print axioms Live.Branch.physical
#print axioms Live.Branch.regular
#print axioms Live.Branch.visibility_prune
#print axioms Live.Branch.sweep_family
#print axioms Live.Branch.fair_family
#print axioms Live.Branch.edge
#print axioms Live.Branch.local_extension
#print axioms Live.Branch.exact_cuts
#print axioms Live.gate_on
#print axioms Live.gate_off
#print axioms Live.strip_at
#print axioms Live.mask_at
#print axioms Live.alignment
#print axioms Live.aligned
#print axioms Live.row_link
#print axioms Live.row_block
#print axioms Live.bank_link
#print axioms Live.switch_link
#print axioms Live.Store.presentV
#print axioms Live.Store.presentU
#print axioms Live.install
#print axioms Live.dispatch
#print axioms Live.Flow.lit
#print axioms Live.Flow.unlit
#print axioms Live.Store.library
#print axioms Live.Store.pop
#print axioms Live.Store.continuation
#print axioms Live.Store.seek
#print axioms Live.flow_rep
#print axioms Live.flow_step
#print axioms Live.one_step
#print axioms Live.recursive_step
#print axioms Live.LateLink.iter_trace
#print axioms Live.recursive_orbit
#print axioms Live.successor_shrink
#print axioms Live.query_bound
#print axioms Live.readCall_reach
#print axioms Live.decode_ctx
#print axioms Live.query_sound
#print axioms Live.read_prefix
#print axioms Live.exact_reach
#print axioms Live.physical_call
#print axioms Live.persist
#print axioms Live.fair_prefix
#print axioms Live.call_explicit
#print axioms Live.Universal.linear
#print axioms Live.Universal.outputs_iff
#print axioms Live.Universal.via_clock
#print axioms Live.Universal.all_functions
#print axioms Live.Universal.via_sweep
#print axioms Live.Universal.via_fair
#print axioms Live.Universal.recursive_universality
#print axioms Live.successor_prune
#print axioms Live.iter_prune
#print axioms Live.iter_occ
#print axioms Live.same_address
#print axioms Live.prune_normal
#print axioms Live.Flow.replace_head_marker
#print axioms Live.Flow.marker_independence
#print axioms Live.alarm_on
#print axioms Live.alarm_off
#print axioms Live.detect_iff
#print axioms Live.detect_prune
#print axioms Live.accepts_sound
#print axioms Live.accepts_after
#print axioms Live.accepts_exact
#print axioms Live.accepts_record
#print axioms Live.Simple.step
#print axioms Live.Simple.seq
#print axioms Live.Simple.guard
#print axioms Live.Simple.alt
#print axioms Live.Simple.loop
#print axioms Live.Simple.until
#print axioms Live.Simple.strict_occ
#print axioms Live.Simple.pullback
#print axioms Live.simple_successor
#print axioms Live.detect_regular
#print axioms Live.test_regular
#print axioms Live.Universal.test_iff
#print axioms Live.Universal.test_record
#print axioms Live.Universal.test_sweep
#print axioms Live.Universal.test_fair
#print axioms Live.Universal.regular_universality
#print axioms Live.Limits.every_entry
#print axioms Live.Limits.every_entry_physical
#print axioms StarlingAlgebra.model
#print axioms Shield.kept
#print axioms Shield.Dark.cone
#print axioms Shield.old_stable
#print axioms Shield.tag_stable
#print axioms Shield.Book.seek
#print axioms Shield.enabled
#print axioms Shield.disabled
#print axioms Shield.decompose
#print axioms Shield.sound
#print axioms Shield.persist
#print axioms Shield.closed
#print axioms Shield.one_choice
#print axioms Shield.interval
#print axioms Shield.futures
#print axioms Shield.occurs
#print axioms Shield.stack_correct
#print axioms Shield.decode_ctx
#print axioms Shield.tape_readout
#print axioms Shield.linear_size
#print axioms Shield.branch_bound
#print axioms Shield.mode_bound
#print axioms Shield.starvation
#print axioms Shield.fair_progress
#print axioms Shield.canonical_progress
#print axioms Shield.avoidance
#print axioms Shield.avoid_right
#print axioms Shield.run_unique
#print axioms Shield.query_iff
#print axioms Shield.query_legal
#print axioms Shield.query_fair
#print axioms Shield.no_total_coverage
#print axioms Shield.FiniteBranching.path_exact
#print axioms Shield.FiniteBranching.source_iff
#print axioms Shield.FiniteBranching.length_bound
#print axioms Shield.FiniteBranching.encode_unique
#print axioms Shield.FiniteBranching.parse_encode
#print axioms Shield.FiniteBranching.visible_exact
#print axioms Shield.FiniteBranching.occurs_iff
#print axioms Shield.FiniteBranching.vertex_iff
#print axioms Shield.FiniteBranching.edge_iff
#print axioms Shield.FiniteBranching.graph_through
#print axioms Shield.FiniteBranching.canonical_graph
#print axioms Shield.FiniteBranching.all_tables
#print axioms Shield.FiniteBranching.encode_prefix
#print axioms Shield.FiniteBranching.action_exact
#print axioms Shield.FiniteBranching.futures
#print axioms Shield.FiniteBranching.one_action
#print axioms Shield.FiniteBranching.boundary
#print axioms Shield.FiniteBranching.binary_prefix
#print axioms Shield.FiniteBranching.exits
#print axioms Shield.FiniteBranching.readSite_iff
#print axioms Shield.FiniteBranching.mem_nodes
#print axioms Shield.FiniteBranching.mem_links
#print axioms Shield.FiniteBranching.extracted_graph
#print axioms Shield.FiniteBranching.local_step
#print axioms Shield.FiniteBranching.continuation
#print axioms DirectCertified.universality
#print axioms DirectNesting.checkpoint_off_root
#print axioms DirectNesting.strict_ancestry
#print axioms MultiwayGhost.scan_all_unsound
#print axioms OffRouteSignal.always_live
#print axioms OffRouteSignal.scan_any_subtree_fails
#print axioms OffRouteSignal.concrete
#print axioms Shield.DecodedGraph.vertex_exact
#print axioms Shield.DecodedGraph.edge_exact
#print axioms Shield.DecodedGraph.graph_through
#print axioms Shield.DecodedGraph.canonical_graph
#print axioms Shield.accepts_iff
#print axioms Shield.accepts_regular
#print axioms Shield.schedules_differ
#print axioms Shield.Sweep.opening
#print axioms Shield.Sweep.eventual
#print axioms Shield.Sweep.recover
#print axioms Shield.Universal.via_sweep
#print axioms Shield.Universal.via_clock
#print axioms Shield.Universal.via_fair
#print axioms Shield.Universal.all_functions
#print axioms Shield.Universal.linear
#print axioms Shield.Universal.code_inj
#print axioms Shield.Universal.problem_code
#print axioms Shield.Universal.dictionary
#print axioms Shield.Universal.primitive
#print axioms Shield.Universal.seeded_test
#print axioms Shield.Universal.regular_re
#print axioms Shield.Universal.one_fixed_target
#print axioms Shield.Universal.lift_reduction
#print axioms Shield.Universal.undecidable
#print axioms Shield.Universal.re_complete
#print axioms Shield.Universal.durable
#print axioms Shield.Universal.uniform_compiler
#print axioms Shield.Universal.Copier.uniform_bound
#print axioms Shield.Universal.Copier.no_wrapper
#print axioms Shield.Universal.Copier.no_valid_reduction
#print axioms Shield.Universal.Copier.splitting_regular
#print axioms Shield.Universal.Copier.no_splitting
#print axioms Shield.Universal.Copier.separation
#print axioms Shield.Blind.At.step
#print axioms Shield.Blind.locate
#print axioms Shield.Blind.Link.activity
#print axioms Shield.Blind.Link.replay
#print axioms Shield.Blind.correct
#print axioms Shield.Blind.activities
#print axioms Shield.Blind.no_common_marker
#print axioms Shield.Blind.no_common_record
#print axioms Shield.Blind.same_profile
#print axioms Shield.Blind.no_activity_locator
#print axioms Shield.Switch.inactive
#print axioms Shield.Switch.activated
#print axioms Shield.Switch.active
#print axioms Shield.Switch.safe
#print axioms Shield.Switch.unique_port
#print axioms Shield.Switch.stable
#print axioms Shield.Switch.reachable
#print axioms Shield.Switch.flip_bit
#print axioms DepthS.Interpreter.Explicit.universal
#print axioms DepthS.Interpreter.Explicit.functions
#print axioms DepthS.Interpreter.Explicit.languages
#print axioms DepthS.Interpreter.Explicit.first
#print axioms DepthS.Interpreter.Explicit.load_program
#print axioms DepthS.Interpreter.Explicit.writes
#print axioms DepthS.Interpreter.Explicit.unpack_pack
#print axioms DepthS.Interpreter.Shared.check_iff
#print axioms DepthS.Interpreter.Shared.builds
#print axioms DepthS.Interpreter.Decision.size
#print axioms DepthS.Interpreter.Decision.trace
#print axioms DepthS.Interpreter.Decision.detects
#print axioms DepthS.Interpreter.Decision.halts
#print axioms DepthS.Interpreter.Decision.post
#print axioms DepthS.Interpreter.Decision.layout
#print axioms DepthS.Interpreter.Decision.complete
#print axioms DepthS.Interpreter.Decision.hard
#print axioms DepthS.Interpreter.Post.universal
#print axioms DepthS.Interpreter.Post.complete
#print axioms DepthS.Interpreter.Post.comparison
#print axioms DepthS.Interpreter.Post.unary
#print axioms DepthS.Interpreter.Post.substitution
#print axioms DepthS.Interpreter.Post.layout
#print axioms DepthS.Interpreter.Post.constants
#print axioms DepthS.Interpreter.Post.all
#print axioms DepthS.Interpreter.Post.oneWay
#print axioms DepthS.Interpreter.Post.simulate
#print axioms DepthS.Interpreter.Post.report
#print axioms DepthS.Interpreter.Post.limited
#print axioms DepthS.Interpreter.Post.pullback
#print axioms DepthS.Interpreter.Post.hardness
#print axioms DepthS.Interpreter.Post.physical_tape
#print axioms DepthS.Interpreter.Macro.Source.advance
#print axioms DepthS.Interpreter.Macro.Source.stopped
#print axioms DepthS.Interpreter.Macro.Source.atEnd
#print axioms DepthS.Interpreter.Macro.Source.reflect
#print axioms DepthS.Interpreter.Macro.Source.erase
#print axioms DepthS.Interpreter.Macro.Net.proceed
#print axioms DepthS.Interpreter.Macro.perform
#print axioms DepthS.Interpreter.Macro.readOk
#print axioms DepthS.Interpreter.Macro.writeOk
#print axioms DepthS.Interpreter.dimensions
#print axioms DepthS.Interpreter.serial
#print axioms DepthS.Interpreter.first
#print axioms DepthS.Interpreter.halts
#print axioms DepthS.Interpreter.returns
#print axioms DepthS.Interpreter.computes
#print axioms DepthS.Interpreter.from_table
#print axioms DepthS.Interpreter.ordered
#print axioms DepthS.Interpreter.initial_ok
#print axioms DepthS.Interpreter.deterministic
#print axioms DepthS.Interpreter.simulate
#print axioms DepthS.Interpreter.produce
#print axioms DepthS.Interpreter.reflects
#print axioms DepthS.Interpreter.locateRow
#print axioms DepthS.Interpreter.leftMove
#print axioms DepthS.Interpreter.execute
#print axioms DepthS.Interpreter.dispatch
#print axioms DepthS.Interpreter.jumpTo
#print axioms DepthS.Interpreter.jumpLoop
#print axioms DepthS.Interpreter.roundTrip
#print axioms DepthS.Interpreter.finished
#print axioms DepthS.Control.trace_regular
#print axioms DepthS.SerialIO.one_way
#print axioms DepthS.SerialIO.Realizes.domain
#print axioms DepthS.SerialIO.Realizes.permanent
#print axioms DepthS.Reference.simulation
#print axioms DepthS.Reference.replay
#print axioms DepthS.Reference.agrees_iff
#print axioms DepthS.Reference.check_iff
#print axioms DepthS.SerialIO.write_all
#print axioms DepthS.SerialIO.read_all
#print axioms DepthS.SerialIO.sufficient
#print axioms DepthS.Address.postorder
#print axioms DepthS.Address.first_iff
#print axioms DepthS.Address.sites
#print axioms DepthS.Address.total
#print axioms DepthS.Address.antisymm
#print axioms DepthS.Address.trans
#print axioms DepthS.Address.refl
#print axioms DepthS.Address.First.unique
#print axioms DepthS.universality
#print axioms DepthS.Computes.domain
#print axioms DepthS.Computes.permanent
#print axioms DepthS.regular_alarm
#print axioms DepthS.literal
#print axioms DepthS.slide_code
#print axioms DepthS.slide_iff
#print axioms DepthS.lengths
#print axioms DepthS.parse_iff
#print axioms DepthS.first_stop
#print axioms DepthS.fixed_layout
#print axioms DepthS.Dictionary.linear
#print axioms DepthS.Dictionary.primitive
#print axioms DepthS.exact_source
#print axioms DepthS.complete_at
#print axioms DepthS.re_complete
#print axioms DepthS.regular_re
#print axioms DepthS.innermost
#print axioms DepthS.Codebook.one
#print axioms DepthS.Codebook.all_steps
#print axioms DepthS.Codebook.completed
#print axioms DepthS.Codebook.checkpoint
#print axioms DepthS.Codebook.exclusive
#print axioms DepthS.Codebook.exactly_once
#print axioms DepthS.Codebook.at_fire
#print axioms DepthS.Codebook.fire_bounds
#print axioms DepthS.Codebook.interval
#print axioms DepthS.Codebook.unbounded_gaps
#print axioms DepthS.Codebook.fired_iff
#print axioms DepthS.Codebook.call_timed
#print axioms DepthS.Codebook.elapsed_bounds
#print axioms DepthS.triangle_eq
#print axioms DepthS.Codebook.flat_space
#print axioms DepthS.Codebook.shared_space
#print axioms DepthS.Codebook.space_at_call
#print axioms DepthS.prune_eq
#print axioms DepthS.Codebook.reader_visits
#print axioms DepthS.Machine.dimensions
#print axioms DepthS.Machine.capacity
#print axioms DepthS.Machine.exact
#print axioms DepthS.Machine.emits
#print axioms DepthS.direct_halt
#print axioms DepthS.post_halt
#print axioms DepthS.Split.regular
#print axioms DepthS.Split.bounded
#print axioms DepthS.Split.separation
#print axioms DepthS.Split.same_order
#print axioms DepthS.Control.same_scheduler
#print axioms DepthS.Control.same_run
#print axioms DepthS.Control.regular
#print axioms DepthS.Control.bounded
#print axioms DepthS.Control.separation
#print axioms DepthS.Race.inner
#print axioms DepthS.Branch.Align.sound
#print axioms DepthS.Branch.Align.lift
#print axioms DepthS.Branch.Align.exact
#print axioms DepthS.Branch.Align.visible_iff
#print axioms DepthS.Branch.Align.unique
#print axioms DepthS.Branch.Reach.genuine
#print axioms DepthS.Branch.Twins.simulates
#print axioms DepthS.Branch.Twins.exact_source
#print axioms DepthS.Branch.Machine₂.capacity
#print axioms DepthS.Branch.Machine₂.multiway
#print axioms DepthS.Branch.Machine₂.every_cut
#print axioms DepthS.Branch.Machine₂.observes
#print axioms DepthS.Branch.Machine₂.raw
#print axioms DepthS.Branch.Machine₂.expose
#print axioms DepthS.Branch.Machine₂.reach_token
#print axioms DepthS.Branch.regular_query
#print axioms DepthS.Branch.regular_history
#print axioms DepthS.Branch.regular_visible
#print axioms DepthS.Branch.regular_token
#print axioms DepthS.Branch.any_token
#print axioms DepthS.Branch.Fuel.accounting
#print axioms DepthS.Branch.Align.escape
#print axioms DepthS.Branch.Align.infinite
#print axioms DepthS.Branch.Align.stream
#print axioms DepthS.Branch.Align.realize
#print axioms DepthS.Branch.Machine₂.infinite_cuts
#print axioms DepthS.Branch.Machine₂.single_branch
#print axioms DepthS.Branch.Machine₂.all_branches
#print axioms DepthS.Branch.Machine₂.may
#print axioms DepthS.Branch.Machine₂.must
#print axioms DepthS.Branch.Machine₂.permanent
#print axioms DepthS.Branch.Line.race
#print axioms DepthS.Branch.Align.compare
#print axioms DepthS.Branch.Align.replay
#print axioms DepthS.Branch.Machine₂.linear_graph
#print axioms DepthS.Branch.Machine₂.line_total
#print axioms DepthS.Branch.Machine₂.line_exact
#print axioms DepthS.Branch.Align.receipts_exact
#print axioms DepthS.Branch.Machine₂.line_output
#print axioms DepthS.Branch.Machine₂.literal_history
#print axioms DepthS.Physical.walk_enc
#print axioms DepthS.Physical.tape
#print axioms DepthS.Codebook.physical_history
#print axioms DepthS.Codebook.at_receipt
#print axioms DepthS.same_interface
#print axioms DepthS.Branch.Machine₂.physical_edge
#print axioms DepthS.Branch.Machine₂.message_contents
#print axioms DepthS.Branch.Machine₂.projected
#print axioms DepthS.Branch.Machine₂.beginning
#print axioms DepthS.Branch.Machine₂.first_tape
#print axioms DepthS.Branch.Machine₂.last_tape
#print axioms DepthS.Branch.Machine₂.screen
#print axioms DepthS.Branch.Machine₂.initial_display
#print axioms DepthS.Branch.Machine₂.forward
#print axioms DepthS.Branch.Machine₂.backward
#print axioms DepthS.Branch.Machine₂.finite_future
#print axioms DepthS.Branch.Machine₂.reached
#print axioms DepthS.Branch.Machine₂.outgoing
#print axioms DepthS.Branch.Machine₂.same_vertex
#print axioms DepthS.Branch.Machine₂.quotient_graph
#print axioms DepthS.Branch.Machine₂.all_paths
#print axioms DepthS.Branch.Machine₂.only_paths
#print axioms DepthS.Branch.Machine₂.point_step
#print axioms DepthS.Branch.Machine₂.snapshot_cfg
#print axioms DepthS.Branch.Machine₂.source_future
#print axioms DepthS.Branch.Machine₂.single_contraction
#print axioms DepthS.Branch.Machine₂.first_cfg
#print axioms DepthS.Branch.Machine₂.realize_from
#print axioms DepthS.Branch.Machine₂.configuration_graph
#print axioms DepthS.Branch.Machine₂.configuration_runs
#print axioms DepthS.Inner.diamond
#print axioms DepthS.Inner.confluent
#print axioms DepthS.Limits.unrestricted
#print axioms DepthS.Limits.ordered
#print axioms DepthS.Head.Spine.advance
#print axioms DepthS.Head.uniform
#print axioms DepthS.Head.same_trace
#print axioms DepthS.Head.representation
#print axioms DepthS.Head.silent
#print axioms DepthS.Head.bounded
#print axioms DepthS.Head.trace_regular
#print axioms DepthS.Head.eventual_regular
#print axioms DepthS.Head.primitive
#print axioms DepthS.Head.separation
#print axioms DepthS.Local.strikes
#print axioms DepthS.Local.selects
#print axioms DepthS.Local.inspect
#print axioms DepthS.Local.stop_iff
#print axioms DepthS.Local.report
#print axioms DepthS.Local.short_log
#print axioms DepthS.Local.transcript
#print axioms DepthS.Local.agreement
#print axioms DepthS.Local.literal_log
#print axioms DepthS.Interpreter.Explicit.local_readout
#print axioms DepthS.Interpreter.Explicit.online
#print axioms DepthS.Interpreter.Explicit.prefix_languages
#print axioms DepthS.Interpreter.Script.writes
#print axioms DepthS.Interpreter.Script.correct
#print axioms DepthS.Interpreter.Complement.size
#print axioms DepthS.Interpreter.Complement.correct
#print axioms DepthS.Interpreter.Complement.last
#print axioms DepthS.Interpreter.Complement.at_redex
#print axioms Live.Branch.Raw.first_change
#print axioms Live.Branch.Raw.graph
#print axioms Live.Branch.Raw.later
#print axioms Live.Branch.Raw.isolated
#print axioms Live.Branch.Raw.interpolate
#print axioms Live.Branch.Raw.concatenate
#print axioms Live.Branch.Raw.changed
#print axioms Live.Branch.Raw.wait_at
#print axioms Live.Branch.Raw.Delay.projects
#print axioms Live.Branch.Raw.Delay.transfer
#print axioms Live.Branch.Raw.schedule
#print axioms Live.Branch.Raw.serialize
#print axioms Live.Branch.Raw.all_trees
#print axioms Live.Branch.Raw.has_branch
#print axioms Live.Branch.Raw.one_path
#print axioms Live.Branch.Raw.config_paths
#print axioms Live.Branch.Raw.separate
#print axioms Live.Branch.Raw.exact_read
#print axioms Live.Branch.Raw.count_bound
#print axioms Live.Branch.Raw.Uniform.bounded
#print axioms Live.Branch.Raw.Uniform.graph
#print axioms Live.Branch.Raw.Uniform.sound_all
#print axioms Live.Branch.Raw.Uniform.downstream
#print axioms Live.Branch.Raw.Uniform.lift_path
#print axioms Live.Branch.Raw.Uniform.present_regular
#print axioms Live.Branch.Raw.Uniform.pruned
#print axioms Live.Branch.Raw.Uniform.persistent
#print axioms Live.Branch.Raw.Uniform.all_trees
#print axioms Live.Branch.Raw.Uniform.schedule
#print axioms Live.Branch.Raw.Uniform.serialize
#print axioms Live.Branch.Raw.Query.Code.measured
#print axioms Live.Branch.Raw.Query.Code.limit
#print axioms Live.Branch.Raw.Query.evaluate
#print axioms Live.Branch.Raw.Query.budget
#print axioms Live.Branch.Raw.Labels.fast
#print axioms Live.Branch.Raw.Labels.scan_eq
#print axioms Live.Branch.Raw.Labels.read_eq
#print axioms Live.Branch.Raw.Labels.label_bound
#print axioms Live.Branch.Raw.Uniform.key_count
#print axioms Live.Branch.Raw.Uniform.evaluation
#print axioms Live.Branch.Raw.Uniform.polynomial
#print axioms Live.Branch.Raw.Uniform.encoded_size
#print axioms Live.Branch.Raw.Uniform.fair_iff
#print axioms Live.Branch.Raw.Uniform.material
#print axioms Live.Branch.Raw.Uniform.freeze
#print axioms Live.Branch.Raw.Uniform.fair_exists
#print axioms Live.Branch.Raw.Uniform.exhaustive
#print axioms Live.Branch.Raw.Uniform.well_formed
#print axioms Live.Branch.Raw.Uniform.inclusion
#print axioms Live.Branch.Raw.Uniform.exact_traces
#print axioms Live.Branch.Raw.Uniform.exact_images
#print axioms Live.Branch.Raw.Uniform.Boundary.word_iff
#print axioms Live.Branch.Raw.Uniform.Boundary.sound
#print axioms Live.Branch.Raw.Uniform.Boundary.config_sound
#print axioms Live.Branch.Raw.Uniform.Boundary.silent_iff
#print axioms Live.Branch.Raw.Uniform.Boundary.forced
#print axioms Live.Branch.Raw.Uniform.Boundary.unique
#print axioms Live.Branch.Raw.Uniform.Boundary.unavoidable
#print axioms Live.Branch.Raw.Uniform.Boundary.unavoidable_forks
#print axioms Live.Branch.Raw.Uniform.Boundary.streams
#print axioms Live.Branch.Raw.Uniform.Boundary.spectrum
#print axioms Live.Branch.Raw.Uniform.Boundary.config_spectrum
#print axioms Live.Branch.Raw.Uniform.Directed.criterion
#print axioms Live.Branch.Raw.Uniform.Directed.exact_chains
#print axioms Live.Branch.Raw.Uniform.Visible.criterion
#print axioms Live.Branch.Raw.Uniform.Visible.image_criterion
#print axioms DepthS.Memory.Monitor.distinguish
#print axioms DepthS.Memory.disjoint
#print axioms DepthS.Memory.common_memory
#print axioms DepthS.Memory.lower_bound
#print axioms DepthS.Memory.unrestricted
#print axioms Live.Branch.Raw.Uniform.Clocks.step_iff
#print axioms Live.Branch.Raw.Uniform.Clocks.reach_iff
#print axioms Live.Branch.Raw.Uniform.Clocks.grow
#print axioms Live.Branch.Raw.Uniform.Clocks.fair_components
#print axioms Live.Branch.Raw.Uniform.Clocks.fair_checkpoints
#print axioms Live.Branch.Raw.Uniform.Clocks.third_moves
#print axioms Live.Branch.Raw.Uniform.Causal.advance
#print axioms Live.Branch.Raw.Uniform.Causal.visible
#print axioms Live.Branch.Raw.Uniform.Causal.sound
#print axioms Live.Branch.Raw.Uniform.Causal.local_step
#print axioms Live.Branch.Raw.Uniform.Causal.next_choice
#print axioms Live.Branch.Raw.Uniform.Causal.exact_future
#print axioms Live.Branch.Raw.Uniform.Causal.common_at
#print axioms Live.Branch.Raw.Uniform.Causal.fair_from
#print axioms Live.Branch.Raw.Uniform.Causal.fair_progress
#print axioms Live.Branch.Raw.Uniform.Causal.fair_stream
#print axioms SpineOrbit.Seed.physical
#print axioms SpineOrbit.Seed.classical_example
#print axioms SpineOrbit.Reader.correct
#print axioms SpineOrbit.Reader.seed
#print axioms SpineOrbit.Reader.classical
#print axioms SpineRegular.regular
#print axioms SpineRegular.separation
#print axioms SpineRegular.challenge_pr
#print axioms SpineSignals.ordered
#print axioms SpineSignals.exact
#print axioms SpineSignals.sound
#print axioms SpineSignals.head_step
#print axioms SpineSignals.live
#print axioms SpineSnapshot.history
#print axioms SpineSnapshot.exact
#print axioms SpineSnapshot.persistent
#print axioms SpineSnapshot.Transducer.pass_ok
#print axioms SpineSnapshot.Transducer.regular
#print axioms DepthS.Interpreter.SpineGuest.universal
#print axioms SpineCounter.Compiler.perform
#print axioms SpineCounter.Compiler.reaches
#print axioms SpineCounter.Compiler.reflect
#print axioms SpineCounter.Compiler.evaluate
#print axioms SpinePush.oneBlock
#print axioms SpinePush.simulation
#print axioms SpinePush.prefix_safe
#print axioms SpinePush.answer
#print axioms SpinePush.unique
#print axioms SpineUniversal.writes
#print axioms SpineUniversal.live
#print axioms SpineUniversal.history
#print axioms SpineUniversal.persistent
#print axioms SpineUniversal.simulation
#print axioms SpineUniversal.top_only
#print axioms SpineUniversal.width
#print axioms SpineUniversal.stack_bound
#print axioms SpineUniversal.detects
#print axioms SpineUniversal.universal
#print axioms SpineUniversal.separation
#print axioms DepthS.Interpreter.ClosedLO.size
#print axioms DepthS.Interpreter.ClosedLO.loaded
#print axioms DepthS.Interpreter.ClosedLO.mirror_step
#print axioms DepthS.Interpreter.ClosedLO.mirror_halt
#print axioms DepthS.Interpreter.ClosedLO.simulate
#print axioms DepthS.Interpreter.ClosedLO.loaded_iff
#print axioms DepthS.Interpreter.ClosedLO.copy
#print axioms DepthS.Interpreter.ClosedLO.stops
#print axioms DepthS.Interpreter.ClosedLO.orient
#print axioms DepthS.Interpreter.ClosedLO.splitPrint
#print axioms DepthS.Interpreter.ClosedLO.writer_states
#print axioms DepthS.Interpreter.ClosedLO.writes
#print axioms DepthS.Interpreter.ClosedLO.transfer
#print axioms DepthS.Interpreter.ClosedLO.back
#print axioms DepthS.Interpreter.ClosedLO.transport
#print axioms DepthS.Interpreter.ClosedLO.output
#print axioms DepthS.Interpreter.ClosedLO.compile
#print axioms DepthS.Interpreter.ClosedLO.functions
#print axioms DepthS.Interpreter.ClosedLO.universal
#print axioms DepthS.Interpreter.ClosedLO.regular
#print axioms DepthS.Interpreter.ClosedLO.separation
#print axioms DepthS.Interpreter.ClosedLO.example_correct
#print axioms StandardS.verified
#print axioms StandardS.parallel_innermost
#print axioms StandardS.streaming
#print axioms StandardS.dynamic
#print axioms StandardS.main
#print axioms Live.Branch.Raw.Uniform.Deterministic.all_orders
#print axioms Live.Branch.OneRoute.universal
#print axioms Live.Branch.OneRoute.joint
#print axioms PureSerial.verified
#print axioms DepthS.Passive.orbit
#print axioms DepthS.Passive.bounded
#print axioms DepthS.Passive.regular
#print axioms DepthS.Passive.separation
#print axioms DepthS.Flexible.universal
#print axioms DepthS.Flexible.periodic_variation
#print axioms DepthS.Flexible.timing
#print axioms StandardS.fair_progress
#print axioms StandardS.address_fair
